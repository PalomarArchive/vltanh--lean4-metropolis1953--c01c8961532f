module

public import Metropolis1953.Basic.RandomMaps
public import Metropolis1953.Method.Convergence
public import Metropolis1953.Method.Minorization
public import Metropolis1953.Method.RigidSpheres

/-! # Section II: small rigid spheres

For rigid spheres that are small compared with the square and the maximum displacement, the method
is ergodic, and its configurations have, after many moves, the canonical probabilities. -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory Filter Topology

section Moves

variable {D N : ℕ} {L : ℝ}

open scoped Classical in
/-- A move of the rigid sphere `i`: the displacement, unless the sphere overlaps another one after
it. The number `ξ₃` is not used. -/
private noncomputable def rigidMove (d₀ α : ℝ) (i : Fin N) (x : Configuration D N L)
    (u : (Fin D → ℝ) × ℝ) : Configuration D N L :=
  if NoOverlap d₀ (displaced α i x u.1) then displaced α i x u.1 else x

private lemma measurableSet_noOverlap (d₀ : ℝ) :
    MeasurableSet {x : Configuration D N L | NoOverlap d₀ x} := by
  have h : {x : Configuration D N L | NoOverlap d₀ x} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x | d₀ ≤ minDist (x i) (x j)} := by
    ext x; simp [NoOverlap]
  rw [h]
  exact .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ measurableSet_le measurable_const
    (measurable_minDist (measurable_pi_apply i) (measurable_pi_apply j))

private lemma measurable_rigidMove (d₀ α : ℝ) (i : Fin N) :
    Measurable fun z : Configuration D N L × ((Fin D → ℝ) × ℝ) ↦ rigidMove d₀ α i z.1 z.2 :=
  Measurable.ite (measurable_displaced α i (measurableSet_noOverlap d₀)) (measurable_displaced α i)
    measurable_fst

/-- A sphere that lands at a distance of at least `d₀` from the others does not overlap them. -/
private lemma rigidMove_eq {d₀ α : ℝ} {i : Fin N} {x : Configuration D N L} (hx : NoOverlap d₀ x)
    {u : (Fin D → ℝ) × ℝ} (h : ∀ j, j ≠ i → d₀ ≤ minDist (displaced α i x u.1 i) (x j)) :
    rigidMove d₀ α i x u = displaced α i x u.1 := by
  have hne (j : Fin N) (hj : j ≠ i) : displaced α i x u.1 j = x j := Function.update_of_ne hj _ _
  refine ite_eq_left fun a b hab ↦ ?_
  rcases eq_or_ne a i with rfl | ha
  · rw [hne b hab.symm]
    exact h b hab.symm
  · rcases eq_or_ne b i with rfl | hb
    · rw [hne a ha]
      refine (h a ha).trans_eq ?_
      simp only [minDist, norm_sub_rev]
    · rw [hne a ha, hne b hb]
      exact hx a b hab

private lemma noOverlap_rigidMove {d₀ α : ℝ} {i : Fin N} {x : Configuration D N L}
    (hx : NoOverlap d₀ x) (u : (Fin D → ℝ) × ℝ) : NoOverlap d₀ (rigidMove d₀ α i x u) := by
  unfold rigidMove
  split_ifs with h
  · exact h
  · exact hx

private lemma rigidRun_eq_trajectory [NeZero N] (d₀ α : ℝ) (x₀ : Configuration D N L)
    (u : ℕ → (Fin D → ℝ) × ℝ) (n : ℕ) :
    rigidRun d₀ α x₀ (fun m ↦ (u m).1) n =
      RandomMaps.trajectory (fun n ↦ rigidMove d₀ α (Fin.ofNat N n)) x₀ u n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rigidRun, RandomMaps.trajectory, ih, rigidMove]

private lemma ofNat_add_self [NeZero N] (n : ℕ) : Fin.ofNat N (n + N) = Fin.ofNat N n := by
  ext; simp

variable [Fact (0 < L)]

/-- The uniform law on the configurations without overlap is stationary for the move of each
sphere, by the symmetry of the a priori probabilities. -/
private lemma rigidMove_stationary (d₀ α : ℝ) (i : Fin N) {B : Set (Configuration D N L)}
    (hB : MeasurableSet B) :
    ∫⁻ x, moveNumbers D {u | rigidMove d₀ α i x u ∈ B}
        ∂ProbabilityTheory.cond volume {x : Configuration D N L | NoOverlap d₀ x} =
      ProbabilityTheory.cond volume {x : Configuration D N L | NoOverlap d₀ x} B := by
  set A := {x : Configuration D N L | NoOverlap d₀ x}
  have hA : MeasurableSet A := measurableSet_noOverlap d₀
  have hG (x : Configuration D N L) :
      MeasurableSet {u : (Fin D → ℝ) × ℝ | displaced α i x u.1 ∈ A} :=
    ((measurable_displaced α i).comp measurable_prodMk_left) hA
  have hm₁ : Measurable fun x : Configuration D N L ↦
      moveNumbers D {u | displaced α i x u.1 ∈ A ∩ B} :=
    measurable_measure_prodMk_left (measurable_displaced α i (hA.inter hB))
  have hm₂ : Measurable fun x : Configuration D N L ↦ moveNumbers D {u | displaced α i x u.1 ∈ A} :=
    measurable_measure_prodMk_left (measurable_displaced α i hA)
  have hsplit (x : Configuration D N L) : moveNumbers D {u | rigidMove d₀ α i x u ∈ B} =
      moveNumbers D {u | displaced α i x u.1 ∈ A ∩ B} +
        B.indicator (fun x ↦ moveNumbers D {u | displaced α i x u.1 ∈ A}ᶜ) x := by
    rw [← measure_inter_add_sdiff _ (hG x)]
    congr 1
    · congr 1
      ext u
      by_cases h : NoOverlap d₀ (displaced α i x u.1) <;> simp [rigidMove, A, h]
    · by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        congr 1
        ext u
        by_cases h : NoOverlap d₀ (displaced α i x u.1) <;> simp [rigidMove, A, h, hx]
      · have h0 : {u | rigidMove d₀ α i x u ∈ B} \ {u | displaced α i x u.1 ∈ A} = ∅ := by
          ext u
          by_cases h : NoOverlap d₀ (displaced α i x u.1) <;> simp [rigidMove, A, h, hx]
        rw [Set.indicator_of_notMem hx, h0, measure_empty]
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_apply, Measure.restrict_apply hB]
  congr 1
  simp only [hsplit]
  rw [lintegral_add_left hm₁, displaced_symmetric α i hA (hA.inter hB), setLIntegral_indicator hB,
    Set.inter_comm B A, ← lintegral_add_left hm₂]
  simp only [measure_add_measure_compl (hG _), measure_univ, setLIntegral_one]

/-- Doeblin's condition for the moves of rigid spheres of a small diameter. -/
private lemma exists_minorization_rigidMove [NeZero N] (hD : 0 < D) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ d₀ ≤ δ, volume {x : Configuration D N L | NoOverlap d₀ x} ≠ 0 ∧
      ∃ m > 0, ∃ φ : Measure (Configuration D N L), φ ≠ 0 ∧
        ∀ x ∈ {x | NoOverlap d₀ x}, ∀ B, MeasurableSet B →
          φ B ≤ Measure.infinitePi (fun _ : ℕ ↦ moveNumbers D) {u |
            RandomMaps.trajectory (fun n ↦ rigidMove d₀ α (Fin.ofNat N n)) x u (m * N) ∈ B} := by
  obtain ⟨δ, hδ, hvol, h⟩ := exists_minorization (D := D) (N := N) (L := L) hD hα
  refine ⟨δ, hδ, fun d₀ hd ↦ ⟨?_, ?_⟩⟩
  · have h0 : {x : Configuration D N L | NoOverlap δ x} ⊆ {x | NoOverlap d₀ x} :=
      fun x hx i j hij ↦ hd.trans (hx i j hij)
    exact (hvol.trans_le (measure_mono h0)).ne'
  · obtain ⟨m, hm, φ, hφ, hmin⟩ := h 1 one_pos le_rfl
    exact ⟨m, hm, φ, hφ, hmin {x | NoOverlap d₀ x} _ (measurableSet_noOverlap d₀)
      (fun n ↦ measurable_rigidMove d₀ α _) (fun _ _ hx u ↦ noOverlap_rigidMove hx u)
      (fun x hx i j hij ↦ hd.trans (hx i j hij))
      fun n x hx u _ hj ↦ rigidMove_eq hx fun j hj' ↦ hd.trans (hj j hj')⟩

end Moves

variable {D N : ℕ} {L : ℝ} [NeZero N]

variable [Fact (0 < L)]

/-- **The method for small rigid spheres** (`II:rigid-canonical`): for every diameter up to some
`δ > 0`, the probabilities after `n` moves tend to those of the canonical ensemble, in which all
configurations without overlap have the same probability density. -/
theorem rigid_convergence (hD : 0 < D) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ d₀ ≤ δ, ∃ C, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x₀ : Configuration D N L, NoOverlap d₀ x₀ →
      ∀ (n : ℕ) (B : Set (Configuration D N L)), MeasurableSet B →
        |(randomNumbers D).real {u | rigidRun d₀ α x₀ (fun m ↦ (u m).1) n ∈ B} -
          volume.real (B ∩ {x | NoOverlap d₀ x}) /
            volume.real {x : Configuration D N L | NoOverlap d₀ x}| ≤ C * r ^ n := by
  obtain ⟨δ, hδ, h⟩ := exists_minorization_rigidMove (D := D) (N := N) (L := L) hD hα
  refine ⟨δ, hδ, fun d₀ hd ↦ ?_⟩
  obtain ⟨hvol, m, hm, φ, hφ, hmin⟩ := h d₀ hd
  have hπ := ProbabilityTheory.cond_isProbabilityMeasure hvol
  have hA := measurableSet_noOverlap (D := D) (N := N) (L := L) d₀
  obtain ⟨C, r, hr, hC⟩ := RandomMaps.exists_geometric_bound (ν := moveNumbers D)
    (fun n ↦ measurable_rigidMove d₀ α (Fin.ofNat N n)) (NeZero.pos N)
    (fun n ↦ by simp only [ofNat_add_self]) hA
    (by rw [ProbabilityTheory.cond_apply hA, Set.inter_compl_self, measure_empty, mul_zero])
    (fun _ _ hx u ↦ noOverlap_rigidMove hx u)
    (fun n B hB ↦ rigidMove_stationary d₀ α (Fin.ofNat N n) hB) hm hφ hmin
  refine ⟨C, r, hr, fun x₀ hx₀ n B hB ↦ ?_⟩
  have := hC x₀ hx₀ n B hB
  rw [measureReal_def (μ := ProbabilityTheory.cond _ _), ProbabilityTheory.cond_apply hA,
    ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm, inv_mul_eq_div] at this
  simp only [rigidRun_eq_trajectory]
  exact this

/-- **Equation (4) for small rigid spheres** (`II:rigid-mean`): the mean over the moves tends to the
mean over the configurations without overlap. -/
theorem rigid_equation4 (hD : 0 < D) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ d₀ ≤ δ, ∀ F : Configuration D N L → ℝ, Measurable F → (∃ K, ∀ x, |F x| ≤ K) →
      ∀ x₀ : Configuration D N L, NoOverlap d₀ x₀ → ∀ᵐ u ∂randomNumbers D,
        Tendsto (fun M : ℕ ↦ (∑ j ∈ Icc 1 M, F (rigidRun d₀ α x₀ (fun m ↦ (u m).1) j)) / M) atTop
          (𝓝 ((∫ x in {x | NoOverlap d₀ x}, F x) /
            volume.real {x : Configuration D N L | NoOverlap d₀ x})) := by
  obtain ⟨δ, hδ, h⟩ := exists_minorization_rigidMove (D := D) (N := N) (L := L) hD hα
  refine ⟨δ, hδ, fun d₀ hd F hF hb x₀ hx₀ ↦ ?_⟩
  obtain ⟨hvol, m, hm, φ, hφ, hmin⟩ := h d₀ hd
  have hπ := ProbabilityTheory.cond_isProbabilityMeasure hvol
  have hA := measurableSet_noOverlap (D := D) (N := N) (L := L) d₀
  have hF' : ∫ x, F x ∂ProbabilityTheory.cond volume {x : Configuration D N L | NoOverlap d₀ x} =
      (∫ x in {x | NoOverlap d₀ x}, F x) /
        volume.real {x : Configuration D N L | NoOverlap d₀ x} := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      inv_mul_eq_div]
    rfl
  simp only [rigidRun_eq_trajectory]
  rw [← hF']
  exact RandomMaps.ae_tendsto_average (ν := moveNumbers D)
    (fun n ↦ measurable_rigidMove d₀ α (Fin.ofNat N n)) (NeZero.pos N)
    (fun n ↦ by simp only [ofNat_add_self]) hA
    (by rw [ProbabilityTheory.cond_apply hA, Set.inter_compl_self, measure_empty, mul_zero])
    (fun _ _ hx u ↦ noOverlap_rigidMove hx u)
    (fun n B hB ↦ rigidMove_stationary d₀ α (Fin.ofNat N n) hB) hm hφ hmin hF hb hx₀

end Metropolis1953
