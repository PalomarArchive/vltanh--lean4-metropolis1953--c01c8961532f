module

public import Metropolis1953.Basic.IntegrableAverages
public import Metropolis1953.Basic.RandomMaps
public import Metropolis1953.Method.Minorization
public import Metropolis1953.Method.Moves

/-! # Section II: the method for the particles in the periodic square

The configurations of the method have, after many moves, the canonical probabilities, and the mean
over the moves is the canonical average, equation (4). The potential is any measurable function of
the distance that is bounded from below at bounded distances. -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory Filter Topology
open scoped ENNReal

section Canonical

variable {D N : ℕ} {L : ℝ}

/-- The distance between two particles in the periodic cube is at most half of the length of its
diagonal. -/
private lemma minDist_le (hL : 0 < L) (a b : Fin D → AddCircle L) :
    minDist a b ≤ √(∑ _k : Fin D, (L / 2) ^ 2) := by
  refine Real.sqrt_le_sqrt (sum_le_sum fun k _ ↦ ?_)
  have h := AddCircle.norm_le_half_period L (x := a k - b k) hL.ne'
  rw [abs_of_pos hL] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- A potential that is bounded from below at bounded distances gives an energy that is bounded from
below. -/
private lemma exists_le_energy (hL : 0 < L) {V : ℝ → ℝ}
    (hbelow : ∀ R, BddBelow (V '' Set.Icc 0 R)) :
    ∃ E₀, ∀ x : Configuration D N L, E₀ ≤ energy V x := by
  obtain ⟨C, hC⟩ := hbelow √(∑ _k : Fin D, (L / 2) ^ 2)
  refine ⟨1 / 2 * ∑ i : Fin N, ∑ j with j ≠ i, C, fun x ↦ ?_⟩
  unfold energy
  gcongr with i _ j _
  exact hC ⟨_, ⟨Real.sqrt_nonneg _, minDist_le hL _ _⟩, rfl⟩

/-- A move after which the potential between the particle and each of the others is at most `C`
increases the energy by a bounded amount. -/
private lemma exists_energy_displaced_le (hL : 0 < L) {V : ℝ → ℝ}
    (hbelow : ∀ R, BddBelow (V '' Set.Icc 0 R)) (C : ℝ) :
    ∃ E₀ ≥ 0, ∀ (α : ℝ) (i : Fin N) (x : Configuration D N L) (ξ : Fin D → ℝ),
      (∀ j, j ≠ i → V (minDist (displaced α i x ξ i) (x j)) ≤ C) →
        energy V (displaced α i x ξ) - energy V x ≤ E₀ := by
  obtain ⟨C₁, hC₁⟩ := hbelow √(∑ _k : Fin D, (L / 2) ^ 2)
  refine ⟨1 / 2 * ∑ i : Fin N, ∑ j with j ≠ i, max (C - C₁) 0,
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ le_max_right _ _),
    fun α i x ξ hnew ↦ ?_⟩
  have hold (a b : Fin D → AddCircle L) : C₁ ≤ V (minDist a b) :=
    hC₁ ⟨_, ⟨Real.sqrt_nonneg _, minDist_le hL _ _⟩, rfl⟩
  have hne (j : Fin N) (hj : j ≠ i) : displaced α i x ξ j = x j := Function.update_of_ne hj _ _
  unfold energy
  rw [← mul_sub, ← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  gcongr with a _ b hb
  have hb : b ≠ a := (mem_filter.1 hb).2
  rcases eq_or_ne a i with rfl | ha
  · rw [hne b hb]
    exact le_max_of_le_left (sub_le_sub (hnew b hb) (hold _ _))
  · rcases eq_or_ne b i with rfl | hb'
    · rw [hne a ha, minDist_comm (x a)]
      exact le_max_of_le_left (sub_le_sub (hnew a ha) (hold _ _))
    · rw [hne a ha, hne b hb', sub_self]
      exact le_max_right _ _

variable [Fact (0 < L)]

/-- The canonical distribution: the volume with the density `exp (-E / kT)`, normalized. -/
private noncomputable def canonicalLaw (V : ℝ → ℝ) (kT : ℝ) : Measure (Configuration D N L) :=
  (∫⁻ x : Configuration D N L, ENNReal.ofReal (Real.exp (-energy V x / kT)))⁻¹ •
    volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-energy V x / kT))

omit [Fact (0 < L)] in
/-- The weight `exp (-E / kT)` is a measurable function of the configuration. -/
private lemma measurable_weight {V : ℝ → ℝ} (hV : Measurable V) (kT : ℝ) :
    Measurable fun x : Configuration D N L ↦ ENNReal.ofReal (Real.exp (-energy V x / kT)) :=
  (Real.measurable_exp.comp ((measurable_energy hV).neg.div_const kT)).ennreal_ofReal

/-- The configuration integral is finite and positive. -/
private lemma lintegral_weight {V : ℝ → ℝ} (hV : Measurable V)
    (hbelow : ∀ R, BddBelow (V '' Set.Icc 0 R)) {kT : ℝ} (hkT : 0 < kT) :
    ∫⁻ x : Configuration D N L, ENNReal.ofReal (Real.exp (-energy V x / kT)) ≠ 0 ∧
      ∫⁻ x : Configuration D N L, ENNReal.ofReal (Real.exp (-energy V x / kT)) ≠ ⊤ := by
  constructor
  · rw [Ne, lintegral_eq_zero_iff (measurable_weight hV kT)]
    intro h
    obtain ⟨x, hx⟩ := h.exists
    exact (Real.exp_pos _).not_ge (ENNReal.ofReal_eq_zero.1 hx)
  · obtain ⟨E₀, hE₀⟩ := exists_le_energy (D := D) (N := N) (Fact.out : 0 < L) hbelow
    refine ne_top_of_le_ne_top (b := ∫⁻ _ : Configuration D N L,
      ENNReal.ofReal (Real.exp (-E₀ / kT))) ?_ (lintegral_mono fun x ↦ ?_)
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · have := hE₀ x
      gcongr

private lemma isProbabilityMeasure_canonicalLaw {V : ℝ → ℝ} (hV : Measurable V)
    (hbelow : ∀ R, BddBelow (V '' Set.Icc 0 R)) {kT : ℝ} (hkT : 0 < kT) :
    IsProbabilityMeasure (canonicalLaw V kT : Measure (Configuration D N L)) := by
  obtain ⟨h₀, h₁⟩ := lintegral_weight (D := D) (N := N) (L := L) hV hbelow hkT
  refine ⟨?_⟩
  rw [canonicalLaw, smul_apply, withDensity_apply _ .univ, setLIntegral_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h₀ h₁]

/-- The integral for the canonical distribution is the canonical average. -/
private lemma integral_canonicalLaw {V : ℝ → ℝ} (hV : Measurable V) (kT : ℝ)
    (F : Configuration D N L → ℝ) : ∫ x, F x ∂canonicalLaw V kT = canonicalAverage V kT F := by
  have h : ∫ x : Configuration D N L, Real.exp (-energy V x / kT) =
      (∫⁻ x : Configuration D N L, ENNReal.ofReal (Real.exp (-energy V x / kT))).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Real.measurable_exp.comp
        ((measurable_energy hV).neg.div_const kT)).aestronglyMeasurable
  rw [canonicalLaw, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    (measurable_weight hV kT) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), canonicalAverage, h,
    ENNReal.toReal_inv, smul_eq_mul, inv_mul_eq_div]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

/-- A property is integrable for the canonical distribution if and only if it has a canonical
average. -/
private lemma integrable_canonicalLaw {V : ℝ → ℝ} (hV : Measurable V)
    (hbelow : ∀ R, BddBelow (V '' Set.Icc 0 R)) {kT : ℝ} (hkT : 0 < kT)
    (F : Configuration D N L → ℝ) :
    Integrable F (canonicalLaw V kT) ↔
      Integrable fun x : Configuration D N L ↦ F x * Real.exp (-energy V x / kT) := by
  obtain ⟨h₀, h₁⟩ := lintegral_weight (D := D) (N := N) (L := L) hV hbelow hkT
  rw [canonicalLaw, integrable_smul_measure (ENNReal.inv_ne_zero.2 h₁) (ENNReal.inv_ne_top.2 h₀),
    integrable_withDensity_iff (measurable_weight hV kT)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The canonical distribution is stationary for the move of each particle. -/
private lemma canonicalLaw_stationary {V : ℝ → ℝ} (hV : Measurable V) {kT : ℝ} (hkT : 0 < kT)
    (α : ℝ) (i : Fin N) {B : Set (Configuration D N L)} (hB : MeasurableSet B) :
    ∫⁻ x, moveNumbers D {u | move V kT α i x u ∈ B} ∂canonicalLaw V kT = canonicalLaw V kT B := by
  have h : Measurable fun x : Configuration D N L ↦ moveNumbers D {u | move V kT α i x u ∈ B} :=
    measurable_measure_prodMk_left (measurable_move hV kT α i hB)
  rw [canonicalLaw, lintegral_smul_measure, smul_apply, withDensity_apply _ hB,
    ← move_stationary hV hkT α i hB,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_weight hV kT) h]
  rfl

variable [NeZero N]

private lemma ofNat_add_self (n : ℕ) : Fin.ofNat N (n + N) = Fin.ofNat N n := by
  ext; simp

/-- The potential between two particles is large only for a small set of the differences of their
positions. -/
private lemma exists_volume_le {V : ℝ → ℝ} (hV : Measurable V) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : ℝ, volume {v : Fin D → AddCircle L | V (minDist v 0) ≤ C}ᶜ ≤ ε := by
  set S : ℕ → Set (Fin D → AddCircle L) := fun n ↦ {v | V (minDist v 0) ≤ n}ᶜ with hS
  have hSm (n : ℕ) : NullMeasurableSet (S n) :=
    (measurableSet_le (hV.comp (measurable_minDist measurable_id measurable_const))
      measurable_const).compl.nullMeasurableSet
  have hanti : Antitone S := fun m n hmn ↦ Set.compl_subset_compl.2
    (Set.ofPred_subset_ofPred.2 fun v hv ↦ hv.trans (Nat.cast_le.2 hmn))
  have hempty : ⋂ n, S n = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun v hv ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (V (minDist v 0))
    exact Set.mem_iInter.1 hv n hn
  have h := tendsto_measure_iInter_atTop (μ := volume) hSm hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at h
  obtain ⟨n, hn⟩ := (h.eventually_lt_const hε).exists
  exact ⟨n, hn.le⟩

/-- Doeblin's condition for the moves with the potential `V`. -/
private lemma exists_minorization_move {V : ℝ → ℝ} (hV : Measurable V)
    (hbelow : ∀ R, BddBelow (V '' Set.Icc 0 R)) {kT α : ℝ} (hkT : 0 < kT) (hα : 0 < α) :
    ∃ m > 0, ∃ φ : Measure (Configuration D N L), φ ≠ 0 ∧
      ∀ x ∈ Set.univ, ∀ B, MeasurableSet B → φ B ≤ Measure.infinitePi (fun _ : ℕ ↦ moveNumbers D)
        {u | RandomMaps.trajectory (fun n ↦ move V kT α (Fin.ofNat N n)) x u (m * N) ∈ B} := by
  obtain ⟨ε, hε, h⟩ := exists_minorization D N L hα
  obtain ⟨C, hC⟩ := exists_volume_le (D := D) (L := L) hV hε
  obtain ⟨E₀, hE₀, hE⟩ := exists_energy_displaced_le (D := D) (N := N) (Fact.out : 0 < L) hbelow C
  obtain ⟨m, hm, φ, hφ, hmin⟩ := h _
    (measurableSet_le (hV.comp (measurable_minDist measurable_id measurable_const))
      measurable_const) hC (Real.exp (-E₀ / kT)) (Real.exp_pos _)
    (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hE₀) hkT.le))
  refine ⟨m, hm, φ, hφ, hmin Set.univ _ .univ (fun n ↦ measurable_move hV kT α _)
    (fun _ _ _ _ ↦ Set.mem_univ _) fun n x _ u hu hj ↦ ?_⟩
  refine ite_eq_left (.inr (hu.trans_le (Real.exp_le_exp.2 ?_)))
  have := hE α _ x u.1 fun j hj' ↦ (congrArg V (minDist_sub_zero _ _)).ge.trans (hj j hj')
  gcongr

end Canonical

variable {D N : ℕ} {L : ℝ} [Fact (0 < L)] [NeZero N]

/-- **The method chooses configurations with the canonical probability** (`II:canonical-space`), pp.
6 to 8: after `n` moves the probability of a set of configurations differs from its canonical
probability by at most `C rⁿ` with `r < 1`, for every configuration at first and every set.

Departure from the paper: its argument counts the systems in each of finitely many states
(`canonical_limit`), which has no meaning for a continuum of configurations. The proof here is by
Doeblin's condition: after some sweeps the law of the configuration is at least a fixed positive
measure, whatever the configuration was at first (`exists_minorization_move`). -/
theorem convergence {V : ℝ → ℝ} (hV : Measurable V)
    (hbelow : ∀ R, BddBelow (V '' Set.Icc 0 R)) {kT α : ℝ} (hkT : 0 < kT) (hα : 0 < α) :
    ∃ C, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ (x₀ : Configuration D N L) (n : ℕ),
      ∀ B : Set (Configuration D N L), MeasurableSet B →
      |(randomNumbers D).real {u | run V kT α x₀ u n ∈ B} - canonicalAverage V kT (B.indicator 1)| ≤
        C * r ^ n := by
  obtain ⟨m, hm, φ, hφ, hmin⟩ :=
    exists_minorization_move (D := D) (N := N) (L := L) hV hbelow hkT hα
  have hπ := isProbabilityMeasure_canonicalLaw (D := D) (N := N) (L := L) hV hbelow hkT
  obtain ⟨C, r, hr, h⟩ := RandomMaps.exists_geometric_bound (ν := moveNumbers D)
    (fun n ↦ measurable_move hV kT α (Fin.ofNat N n)) (NeZero.pos N)
    (fun n ↦ by simp only [ofNat_add_self]) .univ (by simp) (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun n B hB ↦ canonicalLaw_stationary hV hkT α (Fin.ofNat N n) hB) hm hφ hmin
  refine ⟨C, r, hr, fun x₀ n B hB ↦ ?_⟩
  simp only [run_eq_trajectory]
  rw [← integral_canonicalLaw hV, integral_indicator_one hB]
  exact h x₀ (Set.mem_univ _) n B hB

/-- **Equation (4)** (`eq:4`), p. 6: for each fixed property `F` that has a canonical average and
each configuration `x₀` at first, with probability one the mean `1 / M ∑_{j=1}^M F_j` over the
configurations after the moves, in which a configuration is counted again when a move is forbidden,
tends to the canonical average of `F`. The event of probability one may depend on `F` and `x₀`.

Departure from the paper: it deduces (4) from the probabilities of the configurations, but the mean
is over one sequence of moves. For a bounded `F` the proof here bounds the mean square of the sum of
the deviations of `F` by a multiple of `M`, with the rate of `convergence`; for the other `F` it
uses the maximal ergodic theorem (`RandomMaps.ae_tendsto_average_of_integrable`). -/
theorem equation4 {V : ℝ → ℝ} (hV : Measurable V)
    (hbelow : ∀ R, BddBelow (V '' Set.Icc 0 R)) {kT α : ℝ} (hkT : 0 < kT) (hα : 0 < α)
    {F : Configuration D N L → ℝ} (hF : Measurable F)
    (hFi : Integrable fun x : Configuration D N L ↦ F x * Real.exp (-energy V x / kT))
    (x₀ : Configuration D N L) :
    ∀ᵐ u ∂randomNumbers D,
      Tendsto (fun M : ℕ ↦ (∑ j ∈ Icc 1 M, F (run V kT α x₀ u j)) / M) atTop
        (𝓝 (canonicalAverage V kT F)) := by
  obtain ⟨m, hm, φ, hφ, hmin⟩ :=
    exists_minorization_move (D := D) (N := N) (L := L) hV hbelow hkT hα
  have hπ := isProbabilityMeasure_canonicalLaw (D := D) (N := N) (L := L) hV hbelow hkT
  simp only [run_eq_trajectory]
  rw [← integral_canonicalLaw hV]
  exact RandomMaps.ae_tendsto_average_of_integrable (ν := moveNumbers D)
    (fun n ↦ measurable_move hV kT α (Fin.ofNat N n)) (NeZero.pos N)
    (fun n ↦ by simp only [ofNat_add_self]) .univ (by simp) (fun _ _ _ _ ↦ Set.mem_univ _)
    (fun n B hB ↦ canonicalLaw_stationary hV hkT α (Fin.ofNat N n) hB) hm hφ hmin hF
    ((integrable_canonicalLaw hV hbelow hkT F).2 hFi) (Set.mem_univ x₀)

end Metropolis1953
