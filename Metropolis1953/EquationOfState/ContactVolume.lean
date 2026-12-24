module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.Indicator
public import Metropolis1953.EquationOfState.PeriodicSquare

/-! # The volume of the configurations without overlap as a function of the diameter

In the unit square the volume `z(δ)` of the configurations with all the distances at least `δ` has
the derivative `- π δ N n z(δ)`, where `n` is the density of the other particles at the surface of a
particle, for the area of the full ring in the Euclidean plane (`densityNearContact`).

A growth of the diameter excludes the configurations with a pair of particles in a thin shell. Two
pairs are in the shell in a volume of the second order. For one pair, the volume is an integral over
the relative position of the two particles, in polar coordinates, of a continuous function: the
volume of the positions of the others.
-/

@[expose] public section

namespace Metropolis1953.PeriodicSquare

open Finset MeasureTheory Filter Topology

/-- A continuous surjective homomorphism of compact groups preserves the Haar probability
measure. -/
private theorem measurePreserving_hom {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [CompactSpace H]
    [MeasurableSpace H] [BorelSpace H] {μ : Measure G} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    {ν : Measure H} [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    (f : G →+ H) (hf : Continuous f) (hs : Function.Surjective f) : MeasurePreserving f μ ν :=
  AddMonoidHom.measurePreserving hf hs (by simp)

/-- For two different pairs of particles, the two relative positions are independent, and each is
uniform in the periodic square. -/
private theorem volume_two_pairs {N : ℕ} {i j k l : Fin N} (hij : i < j) (hkl : k < l)
    (h : (i, j) ≠ (k, l)) (a b : ℝ) :
    volume.real {x : Configuration 2 N 1 | (a ≤ minDist (x i) (x j) ∧ minDist (x i) (x j) < b) ∧
        a ≤ minDist (x k) (x l) ∧ minDist (x k) (x l) < b} =
      volume.real {y : Fin 2 → AddCircle (1 : ℝ) | a ≤ minDist y 0 ∧ minDist y 0 < b} ^ 2 := by
  let e := fun m : Fin N ↦ Pi.evalAddMonoidHom (fun _ ↦ Fin 2 → AddCircle (1 : ℝ)) m
  let f : Configuration 2 N 1 →+ (Fin 2 → AddCircle (1 : ℝ)) × (Fin 2 → AddCircle (1 : ℝ)) :=
    (e i - e j).prod (e k - e l)
  have hf : Continuous f := by
    change Continuous fun x : Configuration 2 N 1 ↦ (x i - x j, x k - x l)
    fun_prop
  have hs : Function.Surjective f := by
    rintro ⟨y, z⟩
    have hf' : ∀ x, f x = (x i - x j, x k - x l) := fun _ ↦ rfl
    by_cases hi : i = k
    · subst hi
      have hjl : j ≠ l := fun h' ↦ h (by rw [h'])
      refine ⟨Function.update (Function.update 0 j (-y)) l (-z), ?_⟩
      simp [hf', hij.ne, hkl.ne, hjl]
    · by_cases hj : i = l
      · subst hj
        have hkj : k ≠ j := (hkl.trans hij).ne
        refine ⟨Function.update (Function.update 0 j (-y)) k z, ?_⟩
        simp [hf', hij.ne, hkl.ne', hkj.symm]
      · by_cases hjk : j = l
        · subst hjk
          refine ⟨Function.update (Function.update 0 i y) k z, ?_⟩
          simp [hf', hij.ne', hkl.ne', hi]
        · by_cases hjk' : j = k
          · subst hjk'
            refine ⟨Function.update (Function.update 0 i y) l (-z), ?_⟩
            simp [hf', hij.ne', hkl.ne, hj]
          · refine ⟨Function.update (Function.update 0 i y) k z, ?_⟩
            simp [hf', hij.ne', hkl.ne', hi, hjk', Ne.symm hj]
  have hmp : MeasurePreserving f volume volume := measurePreserving_hom f hf hs
  have hm := (measurableSet_ring (L := 1) a b).prod (measurableSet_ring (L := 1) a b)
  have := hmp.measureReal_preimage hm.nullMeasurableSet
  rw [Measure.volume_eq_prod, measureReal_prod_prod, ← sq] at this
  rw [← this]
  congr 1
  ext x
  change _ ↔ (a ≤ minDist (x i - x j) 0 ∧ minDist (x i - x j) 0 < b) ∧
    a ≤ minDist (x k - x l) 0 ∧ minDist (x k - x l) 0 < b
  rw [minDist_sub_zero, minDist_sub_zero]
  rfl

/-- The configuration in which the particle `i` is put at the position `y` relative to the
particle `j`. -/
private def place {N : ℕ} (i j : Fin N) (x : Configuration 2 N 1) (y : Fin 2 → AddCircle (1 : ℝ)) :
    Configuration 2 N 1 := Function.update x i (x j + y)

private theorem continuous_place {N : ℕ} (i j : Fin N) :
    Continuous fun q : Configuration 2 N 1 × (Fin 2 → AddCircle (1 : ℝ)) ↦ place i j q.1 q.2 := by
  unfold place
  fun_prop

private theorem measurePreserving_place {N : ℕ} (i j : Fin N) :
    MeasurePreserving
      (fun q : Configuration 2 N 1 × (Fin 2 → AddCircle (1 : ℝ)) ↦ place i j q.1 q.2) := by
  let f : Configuration 2 N 1 × (Fin 2 → AddCircle (1 : ℝ)) →+ Configuration 2 N 1 :=
    { toFun := fun q ↦ place i j q.1 q.2
      map_zero' := by simp [place]
      map_add' := by
        intro p q
        ext m : 1
        rcases eq_or_ne m i with rfl | hm
        · simp [place, add_add_add_comm]
        · simp [place, hm] }
  refine measurePreserving_hom f (continuous_place i j) fun x ↦ ⟨(x, x i - x j), ?_⟩
  change place i j x (x i - x j) = x
  simp [place]

private theorem minDist_place {N : ℕ} {i j : Fin N} (hij : i ≠ j) (x : Configuration 2 N 1)
    (y : Fin 2 → AddCircle (1 : ℝ)) :
    minDist (place i j x y i) (place i j x y j) = minDist y 0 := by
  simp [place, hij.symm, minDist]

/-! ### Polar coordinates around a particle -/

/-- The indicator of the interval `(-1/2, 1/2]`. -/
private noncomputable def half (u : ℝ) : ENNReal := (Set.Ioc (-(1 / 2)) (1 / 2)).indicator 1 u

private theorem half_of_mem {u : ℝ} (h : u ∈ Set.Ioc (-(1 / 2)) (1 / 2)) : half u = 1 :=
  Set.indicator_of_mem h 1

private theorem half_of_notMem {u : ℝ} (h : u ∉ Set.Ioc (-(1 / 2)) (1 / 2)) : half u = 0 :=
  Set.indicator_of_notMem h 1

private theorem half_le_one (u : ℝ) : half u ≤ 1 := Set.indicator_le_self' (by simp) u

private theorem measurable_half : Measurable half := measurable_one.indicator measurableSet_Ioc

private theorem continuousAt_half {u : ℝ} (h : u ≠ 1 / 2) (h' : u ≠ -(1 / 2)) :
    ContinuousAt half u := by
  by_cases hu : u ∈ Set.Ioc (-(1 / 2) : ℝ) (1 / 2)
  · have : half =ᶠ[𝓝 u] fun _ ↦ 1 := by
      filter_upwards [Ioo_mem_nhds hu.1 (lt_of_le_of_ne hu.2 h)] with v hv
      exact half_of_mem (Set.Ioo_subset_Ioc_self hv)
    exact continuousAt_const.congr this.symm
  · have : half =ᶠ[𝓝 u] fun _ ↦ 0 := by
      rcases lt_or_gt_of_ne h' with h1 | h1
      · filter_upwards [Iio_mem_nhds h1] with v hv
        exact half_of_notMem fun hv' ↦ (hv'.1.trans hv).false
      · have h2 : 1 / 2 < u := by
          by_contra h2
          exact hu ⟨h1, not_lt.1 h2⟩
        filter_upwards [Ioi_mem_nhds h2] with v hv
        exact half_of_notMem fun hv' ↦ (hv'.2.trans_lt hv).false
    exact continuousAt_const.congr this.symm

/-- The point of the periodic square with the polar coordinates `s` and `θ`. -/
private noncomputable def polarPoint (s θ : ℝ) : Fin 2 → AddCircle (1 : ℝ) :=
  fun k ↦ ((![s * Real.cos θ, s * Real.sin θ] k : ℝ) : AddCircle (1 : ℝ))

private theorem continuous_polarPoint : Continuous fun p : ℝ × ℝ ↦ polarPoint p.1 p.2 := by
  refine continuous_pi fun k ↦ ?_
  refine (AddCircle.continuous_mk' _).comp ?_
  fin_cases k
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    fun_prop

/-- The integral of `F` over the part of the circle of radius `s` around zero in the square
`(-1/2, 1/2]²`. -/
private noncomputable def arcIntegral (F : (Fin 2 → AddCircle (1 : ℝ)) → ENNReal) (s : ℝ) :
    ENNReal :=
  ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal s *
    (half (s * Real.cos θ) * half (s * Real.sin θ) * F (polarPoint s θ))

/-- The integral over a ring in polar coordinates. -/
private theorem lintegral_ring {F : (Fin 2 → AddCircle (1 : ℝ)) → ENNReal} (hF : Measurable F)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫⁻ y in {y | a ≤ minDist y 0 ∧ minDist y 0 < b}, F y =
      ∫⁻ s in Set.Ico a b, arcIntegral F s := by
  have hmp := measurePreserving_mk_centered (L := 1)
  have hring := measurableSet_ring (L := 1) a b
  set box : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioc (-(1 / 2)) (1 / 2) with hbox
  have hboxm : MeasurableSet box := .univ_pi fun _ ↦ measurableSet_Ioc
  let G : ℝ × ℝ → ENNReal := fun p ↦ half p.1 * half p.2 *
    ((Set.Ico a b).indicator 1 √(p.1 ^ 2 + p.2 ^ 2) *
      F fun k ↦ ((![p.1, p.2] k : ℝ) : AddCircle (1 : ℝ)))
  have h1 : ∫⁻ y in {y | a ≤ minDist y 0 ∧ minDist y 0 < b}, F y = ∫⁻ p, G p := by
    rw [← hmp.map_eq, setLIntegral_map hring hF hmp.measurable,
      Measure.restrict_restrict (hmp.measurable hring), ← lintegral_indicator
        ((hmp.measurable hring).inter hboxm),
      ← (volume_preserving_finTwoArrow ℝ).symm.lintegral_comp_emb
        (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding]
    refine lintegral_congr fun p ↦ ?_
    have hp : (MeasurableEquiv.finTwoArrow (α := ℝ)).symm p = ![p.1, p.2] := rfl
    rw [hp]
    by_cases hx : ![p.1, p.2] ∈ box
    · have h2 := minDist_mk_zero (L := 1) hx
      have h3 : half p.1 = 1 := half_of_mem (hx 0 trivial)
      have h4 : half p.2 = 1 := half_of_mem (hx 1 trivial)
      simp only [G, h3, h4, one_mul]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h2
      by_cases hr : √(p.1 ^ 2 + p.2 ^ 2) ∈ Set.Ico a b
      · rw [Set.indicator_of_mem hr, Set.indicator_of_mem, Pi.one_apply, one_mul]
        refine ⟨?_, hx⟩
        rw [Set.mem_preimage, Set.mem_ofPred_eq, h2]
        exact hr
      · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem, zero_mul]
        rintro ⟨h5, -⟩
        rw [Set.mem_preimage, Set.mem_ofPred_eq, h2] at h5
        exact hr h5
    · rw [Set.indicator_of_notMem (Set.notMem_subset Set.inter_subset_right hx)]
      have : half p.1 * half p.2 = 0 := by
        by_contra h0
        rw [mul_eq_zero, not_or] at h0
        refine hx fun k _ ↦ ?_
        fin_cases k
        · exact not_not.1 fun h5 ↦ h0.1 (half_of_notMem h5)
        · exact not_not.1 fun h5 ↦ h0.2 (half_of_notMem h5)
      simp only [G, this, zero_mul]
  have hG : Measurable G := by
    have := measurable_half
    refine ((this.comp measurable_fst).mul (this.comp measurable_snd)).mul (.mul ?_ ?_)
    · exact (measurable_one.indicator measurableSet_Ico).comp
        (Continuous.measurable (f := fun p : ℝ × ℝ ↦ √(p.1 ^ 2 + p.2 ^ 2)) (by fun_prop))
    · refine hF.comp (.of_eval fun k ↦ ?_)
      refine AddCircle.measurable_mk'.comp ?_
      fin_cases k
      · exact measurable_fst
      · exact measurable_snd
  have hsub : Set.Ico a b ⊆ Set.Ioi 0 := fun s hs ↦ ha.trans_le hs.1
  rw [h1, ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ (Measurable.aemeasurable (by
      simp only [smul_eq_mul]
      exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
        (hG.comp continuous_polarCoord_symm.measurable))),
    ← Set.inter_eq_left.2 hsub, ← Measure.restrict_restrict measurableSet_Ico,
    ← lintegral_indicator measurableSet_Ico]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs' : ∀ θ, √((s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2) = s := by
    intro θ
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq (le_of_lt hs)]
  by_cases hsr : s ∈ Set.Ico a b
  · rw [Set.indicator_of_mem hsr, arcIntegral]
    simp only [polarCoord_symm_apply, G, hs', Set.indicator_of_mem hsr, Pi.one_apply, one_mul,
      smul_eq_mul]
    rfl
  · rw [Set.indicator_of_notMem hsr]
    simp only [polarCoord_symm_apply, G, hs', Set.indicator_of_notMem hsr, zero_mul, mul_zero,
      smul_zero, lintegral_zero]

private theorem countable_cos_eq (c : ℝ) : {θ : ℝ | Real.cos θ = c}.Countable := by
  rcases Set.eq_empty_or_nonempty {θ : ℝ | Real.cos θ = c} with h | ⟨x, hx⟩
  · simp [h]
  · refine ((Set.countable_range fun k : ℤ ↦ 2 * k * Real.pi + x).union
      (Set.countable_range fun k : ℤ ↦ 2 * k * Real.pi - x)).mono fun θ hθ ↦ ?_
    obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.1 ((show Real.cos x = c from hx).trans hθ.symm)
    exact hk.imp (fun h ↦ ⟨k, h.symm⟩) fun h ↦ ⟨k, h.symm⟩

private theorem countable_sin_eq (c : ℝ) : {θ : ℝ | Real.sin θ = c}.Countable := by
  refine ((countable_cos_eq c).image fun θ ↦ Real.pi / 2 - θ).mono fun θ hθ ↦ ?_
  exact ⟨Real.pi / 2 - θ, by simpa [Real.cos_pi_div_two_sub] using hθ, by simp⟩

/-- The integral over the arcs is continuous: the boundary of the square meets each circle in a null
set. -/
private theorem continuousAt_arcIntegral {Φ : ℝ × (Fin 2 → AddCircle (1 : ℝ)) → ENNReal}
    (hΦ : Continuous Φ) (h1 : ∀ p, Φ p ≤ 1) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    ContinuousAt (fun p : ℝ × ℝ ↦ arcIntegral (fun y ↦ Φ (p.1, y)) p.2) (t, s) := by
  have hpt := continuous_polarPoint
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ ENNReal.ofReal (s + 1))
    ?_ ?_ (by simp [ENNReal.mul_eq_top]) ?_
  · refine Eventually.of_forall fun p ↦ ?_
    have h2 := measurable_half.comp
      (Continuous.measurable (f := fun θ ↦ p.2 * Real.cos θ) (by fun_prop))
    have h3 := measurable_half.comp
      (Continuous.measurable (f := fun θ ↦ p.2 * Real.sin θ) (by fun_prop))
    have h4 : Measurable fun θ ↦ Φ (p.1, polarPoint p.2 θ) :=
      Continuous.measurable (hΦ.comp (continuous_const.prodMk
        (hpt.comp (f := fun θ ↦ (p.2, θ)) (by fun_prop))))
    exact ((h2.mul h3).mul h4).const_mul _
  · have : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, s), p.2 < s + 1 :=
      continuous_snd.continuousAt.eventually_lt_const (lt_add_one s)
    filter_upwards [this] with p hp
    refine Eventually.of_forall fun θ ↦ ?_
    calc _ ≤ ENNReal.ofReal (s + 1) * (1 * 1 * 1) := by
          gcongr
          · exact half_le_one _
          · exact half_le_one _
          · exact h1 _
      _ = _ := by simp
  · have hnull : ∀ᵐ θ : ℝ, Real.cos θ ≠ 1 / 2 / s ∧ Real.cos θ ≠ -(1 / 2) / s ∧
        Real.sin θ ≠ 1 / 2 / s ∧ Real.sin θ ≠ -(1 / 2) / s := by
      have hc := fun c ↦ (countable_cos_eq c).ae_notMem volume
      have hs := fun c ↦ (countable_sin_eq c).ae_notMem volume
      filter_upwards [hc (1 / 2 / s), hc (-(1 / 2) / s), hs (1 / 2 / s), hs (-(1 / 2) / s)]
        with θ a b c d using ⟨a, b, c, d⟩
    filter_upwards [ae_restrict_of_ae hnull] with θ hθ
    simp only [ne_eq, eq_div_iff hs.ne', mul_comm _ s] at hθ
    have h2 : Tendsto (fun p : ℝ × ℝ ↦ half (p.2 * Real.cos θ)) (𝓝 (t, s))
        (𝓝 (half (s * Real.cos θ))) :=
      (continuousAt_half hθ.1 hθ.2.1).tendsto.comp (Continuous.tendsto (by fun_prop) (t, s))
    have h3 : Tendsto (fun p : ℝ × ℝ ↦ half (p.2 * Real.sin θ)) (𝓝 (t, s))
        (𝓝 (half (s * Real.sin θ))) :=
      (continuousAt_half hθ.2.2.1 hθ.2.2.2).tendsto.comp (Continuous.tendsto (by fun_prop) (t, s))
    have h4 : Tendsto (fun p : ℝ × ℝ ↦ Φ (p.1, polarPoint p.2 θ)) (𝓝 (t, s))
        (𝓝 (Φ (t, polarPoint s θ))) :=
      Continuous.tendsto (hΦ.comp (continuous_fst.prodMk
        (hpt.comp (f := fun p : ℝ × ℝ ↦ (p.2, θ)) (by fun_prop)))) (t, s)
    have h5 : Tendsto (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) (𝓝 (t, s)) (𝓝 (ENNReal.ofReal s)) :=
      ENNReal.tendsto_ofReal (Continuous.tendsto continuous_snd (t, s))
    have hne : ∀ u, half u ≠ ⊤ := fun u ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (half_le_one u)
    have hneΦ : ∀ p, Φ p ≠ ⊤ := fun p ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (h1 p)
    exact ENNReal.Tendsto.mul h5 (.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top (hne _) (hne _))
      (hneΦ _))) (ENNReal.Tendsto.mul (ENNReal.Tendsto.mul h2 (.inr (hne _)) h3 (.inr (hne _)))
        (.inr (hneΦ _)) h4 (.inr (ENNReal.mul_ne_top (hne _) (hne _)))) (.inr ENNReal.ofReal_ne_top)

private theorem arcIntegral_le {F : (Fin 2 → AddCircle (1 : ℝ)) → ENNReal} (hF : ∀ y, F y ≤ 1)
    (s : ℝ) : arcIntegral F s ≤ ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal s := by
  calc arcIntegral F s ≤ ∫⁻ _ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal s * (1 * 1 * 1) := by
        unfold arcIntegral
        gcongr
        · exact half_le_one _
        · exact half_le_one _
        · exact hF _
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
      congr 2
      · ring
      · simp

/-! ### The volume of the configurations with one pair in a shell -/

/-- All the distances but that between the particles `i` and `j` are at least `t`. -/
private def Apart {N : ℕ} (i j : Fin N) (t : ℝ) (x : Configuration 2 N 1) : Prop :=
  ∀ k l, k ≠ l → (k, l) ≠ (i, j) → (k, l) ≠ (j, i) → t ≤ minDist (x k) (x l)

private theorem isClosed_apart {N : ℕ} (i j : Fin N) (t : ℝ) :
    IsClosed {x : Configuration 2 N 1 | Apart i j t x} := by
  simp only [Apart, Set.ofPred_forall]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun l ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_le continuous_const (by fun_prop)

/-- The volume of the positions of the particles for which all the distances but that between `i`
and `j` are at least `t`, when `i` is at the position `y` relative to `j`. -/
private noncomputable def othersVolume {N : ℕ} (i j : Fin N)
    (p : ℝ × (Fin 2 → AddCircle (1 : ℝ))) : ENNReal :=
  volume {x : Configuration 2 N 1 | Apart i j p.1 (place i j x p.2)}

private theorem othersVolume_le_one {N : ℕ} (i j : Fin N) (p : ℝ × (Fin 2 → AddCircle (1 : ℝ))) :
    othersVolume i j p ≤ 1 := prob_le_one

private theorem volume_minDist_place_eq {N : ℕ} {i j k l : Fin N} (hkl : k ≠ l)
    (h : (k, l) ≠ (i, j)) (h' : (k, l) ≠ (j, i)) (y : Fin 2 → AddCircle (1 : ℝ)) (c : ℝ) :
    volume {x : Configuration 2 N 1 | minDist (place i j x y k) (place i j x y l) = c} = 0 := by
  have key : ∀ m, m ≠ i → m ≠ j →
      volume {x : Configuration 2 N 1 | minDist (x j + y) (x m) = c} = 0 := by
    intro m hmi hmj
    have h1 := measure_preimage_add_right (volume : Measure (Configuration 2 N 1)) (Pi.single j y)
      {x | minDist (x j) (x m) = c}
    rw [volume_minDist_eq hmj.symm] at h1
    rw [← h1]
    congr 1
    ext x
    simp [hmj]
  by_cases hk : k = i
  · subst hk
    have hlj : l ≠ j := fun h0 ↦ h (by rw [h0])
    simpa [place, hkl.symm] using key l hkl.symm hlj
  · by_cases hl : l = i
    · subst hl
      have hkj : k ≠ j := fun h0 ↦ h' (by rw [h0])
      rw [← key k hkl hkj]
      congr 1
      ext x
      simp [place, hkl, minDist_comm (x k)]
    · simpa [place, hk, hl] using volume_minDist_eq hkl c

private theorem continuous_othersVolume {N : ℕ} (i j : Fin N) : Continuous (othersVolume i j) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, y⟩
  have hc : ∀ p : ℝ × (Fin 2 → AddCircle (1 : ℝ)),
      MeasurableSet {x : Configuration 2 N 1 | Apart i j p.1 (place i j x p.2)} := fun p ↦
    ((isClosed_apart i j p.1).preimage ((continuous_place i j).comp
      (f := fun x ↦ (x, p.2)) (by fun_prop))).measurableSet
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ (hc (t, y)) hc ?_
  have hnull : ∀ᵐ x : Configuration 2 N 1, ∀ k l, k ≠ l → (k, l) ≠ (i, j) → (k, l) ≠ (j, i) →
      minDist (place i j x y k) (place i j x y l) ≠ t := by
    simp only [ae_all_iff]
    intro k l hkl h h'
    exact measure_eq_zero_iff_ae_notMem.1 (volume_minDist_place_eq hkl h h' y t)
  filter_upwards [hnull] with x hx
  have hev : ∀ k l, k ≠ l → (k, l) ≠ (i, j) → (k, l) ≠ (j, i) →
      ∀ᶠ p : ℝ × (Fin 2 → AddCircle (1 : ℝ)) in 𝓝 (t, y),
        (p.1 ≤ minDist (place i j x p.2 k) (place i j x p.2 l) ↔
          t ≤ minDist (place i j x y k) (place i j x y l)) := by
    intro k l hkl h h'
    have hcont : Continuous fun p : ℝ × (Fin 2 → AddCircle (1 : ℝ)) ↦
        minDist (place i j x p.2 k) (place i j x p.2 l) := by
      have := (continuous_place i j).comp (f := fun p : ℝ × (Fin 2 → AddCircle (1 : ℝ)) ↦ (x, p.2))
        (by fun_prop)
      exact continuous_minDist ((continuous_apply k).comp this) ((continuous_apply l).comp this)
    rcases lt_or_gt_of_ne (hx k l hkl h h') with h0 | h0
    · filter_upwards [hcont.continuousAt.eventually_lt continuous_fst.continuousAt h0] with p hp
      exact iff_of_false (not_le.2 hp) (not_le.2 h0)
    · filter_upwards [continuous_fst.continuousAt.eventually_lt hcont.continuousAt h0] with p hp
      exact iff_of_true hp.le h0.le
  have hall := eventually_all.2 fun k ↦ eventually_all.2 fun l ↦ eventually_all.2 fun hkl : k ≠ l ↦
    eventually_all.2 fun h : (k, l) ≠ (i, j) ↦ eventually_all.2 fun h' : (k, l) ≠ (j, i) ↦
      hev k l hkl h h'
  filter_upwards [hall] with p hp
  exact forall_congr' fun k ↦ forall_congr' fun l ↦ forall_congr' fun hkl ↦ forall_congr' fun h ↦
    forall_congr' fun h' ↦ hp k l hkl h h'

/-- The volume of the configurations with the distance between `i` and `j` in `[a, b)` and all the
other distances at least `t`. -/
private noncomputable def shellVolume {N : ℕ} (i j : Fin N) (t a b : ℝ) : ℝ :=
  volume.real {x : Configuration 2 N 1 |
    Apart i j t x ∧ a ≤ minDist (x i) (x j) ∧ minDist (x i) (x j) < b}

private theorem measurableSet_pair {N : ℕ} (i j : Fin N) (a b : ℝ) :
    MeasurableSet
      {x : Configuration 2 N 1 | a ≤ minDist (x i) (x j) ∧ minDist (x i) (x j) < b} := by
  have h : Continuous fun x : Configuration 2 N 1 ↦ minDist (x i) (x j) := by fun_prop
  exact (isClosed_le continuous_const h).measurableSet.inter
    (isOpen_lt h continuous_const).measurableSet

/-- The volume with one pair in the shell is an integral over the distance of this pair. -/
private theorem shellVolume_eq {N : ℕ} {i j : Fin N} (hij : i ≠ j) (t : ℝ) {a : ℝ} (ha : 0 < a)
    (b : ℝ) : shellVolume i j t a b =
      (∫⁻ s in Set.Ico a b, arcIntegral (fun y ↦ othersVolume i j (t, y)) s).toReal := by
  have hS := (isClosed_apart i j t).measurableSet.inter (measurableSet_pair i j a b)
  have hm : Measurable fun y ↦ othersVolume i j (t, y) :=
    ((continuous_othersVolume i j).comp (by fun_prop)).measurable
  rw [← lintegral_ring hm ha, ← lintegral_indicator (measurableSet_ring a b), shellVolume,
    measureReal_def]
  congr 1
  have h := (measurePreserving_place i j).measure_preimage hS.nullMeasurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm
    ((continuous_place i j).measurable hS)] at h
  refine h.symm.trans (lintegral_congr fun y ↦ ?_)
  by_cases hy : a ≤ minDist y 0 ∧ minDist y 0 < b
  · rw [Set.indicator_of_mem (by exact hy), othersVolume]
    congr 1
    ext x
    simp [minDist_place hij, hy]
  · rw [Set.indicator_of_notMem (by exact hy)]
    convert measure_empty (μ := volume)
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, minDist_place hij, hy,
      and_false, Set.mem_empty_iff_false]

/-- The volume of a ring in the periodic square is at most that of the ring in the plane. -/
private theorem volume_ring_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    volume.real {y : Fin 2 → AddCircle (1 : ℝ) | a ≤ minDist y 0 ∧ minDist y 0 < b} ≤
      2 * Real.pi * b * (b - a) := by
  have hb : 0 < b := ha.trans_le hab
  have hπ := Real.pi_pos
  refine ENNReal.toReal_le_of_le_ofReal (by have := sub_nonneg.2 hab; positivity) ?_
  rw [← setLIntegral_one, lintegral_ring measurable_const ha]
  calc _ ≤ ∫⁻ _ in Set.Ico a b, ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal b := by
        refine setLIntegral_mono measurable_const fun s hs ↦ ?_
        refine (arcIntegral_le (fun _ ↦ le_rfl) s).trans ?_
        gcongr
        exact hs.2.le
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]

/-- The density, at the distance `δ`, of the configurations with the distance `δ` between `i` and
`j` and the other distances at least `δ`. -/
private noncomputable def contactVolume {N : ℕ} (i j : Fin N) (δ : ℝ) : ℝ :=
  (arcIntegral (fun y ↦ othersVolume i j (δ, y)) δ).toReal

/-- The volume of the shell `[a, b)` is `b - a` times the density, uniformly in the bound `t` for
the other distances, when `t`, `a` and `b` are near `δ`. -/
private theorem exists_shellVolume_close {N : ℕ} {i j : Fin N} (hij : i ≠ j) {δ : ℝ} (hδ : 0 < δ)
    {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ t a b, |t - δ| < ρ → |a - δ| < ρ → |b - δ| < ρ → a ≤ b →
      |shellVolume i j t a b - contactVolume i j δ * (b - a)| ≤ η * (b - a) := by
  have hle : ∀ t s, arcIntegral (fun y ↦ othersVolume i j (t, y)) s ≠ ⊤ := fun t s ↦
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (arcIntegral_le (fun _ ↦ othersVolume_le_one i j _) s)
  have hc := (ENNReal.tendsto_toReal (hle δ δ)).comp
    (continuousAt_arcIntegral (continuous_othersVolume i j) (othersVolume_le_one i j) δ hδ)
  obtain ⟨ρ, hρ, h⟩ := Metric.tendsto_nhds_nhds.1 hc η hη
  refine ⟨min ρ δ, lt_min hρ hδ, fun t a b ht ha hb hab ↦ ?_⟩
  have ha0 : 0 < a := by
    have := (abs_lt.1 (ha.trans_le (min_le_right _ _))).1
    linarith
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hC : 0 ≤ contactVolume i j δ := ENNReal.toReal_nonneg
  have key : ∀ s ∈ Set.Ico a b, |(arcIntegral (fun y ↦ othersVolume i j (t, y)) s).toReal -
      contactVolume i j δ| < η := by
    intro s hs
    refine h (x := (t, s)) ?_
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    refine ⟨ht.trans_le (min_le_left _ _), abs_lt.2 ⟨?_, ?_⟩⟩
    · have := (abs_lt.1 (ha.trans_le (min_le_left _ _))).1
      linarith [hs.1]
    · have := (abs_lt.1 (hb.trans_le (min_le_left _ _))).2
      linarith [hs.2]
  have hup : ∫⁻ s in Set.Ico a b, arcIntegral (fun y ↦ othersVolume i j (t, y)) s ≤
      ENNReal.ofReal ((contactVolume i j δ + η) * (b - a)) := by
    rw [ENNReal.ofReal_mul (by positivity), ← Real.volume_Ico, ← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun s hs ↦ ?_
    rw [ENNReal.le_ofReal_iff_toReal_le (hle _ _) (by positivity)]
    linarith [(abs_lt.1 (key s hs)).2]
  have hlow : ENNReal.ofReal ((contactVolume i j δ - η) * (b - a)) ≤
      ∫⁻ s in Set.Ico a b, arcIntegral (fun y ↦ othersVolume i j (t, y)) s := by
    rw [ENNReal.ofReal_mul' hba, ← Real.volume_Ico (a := a), ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ico fun s hs ↦ ?_
    rw [ENNReal.ofReal_le_iff_le_toReal (hle _ _)]
    linarith [(abs_lt.1 (key s hs)).1]
  rw [shellVolume_eq hij t ha0, abs_le]
  have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hup
  have h2 := (ENNReal.ofReal_le_iff_le_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup)).1 hlow
  constructor <;> linarith

/-! ### The derivative of the volume of the configurations without overlap -/

private theorem noOverlap_lt_iff {N : ℕ} {i j : Fin N} (hij : i ≠ j) (t u : ℝ)
    (x : Configuration 2 N 1) : NoOverlap t x ∧ minDist (x i) (x j) < u ↔
      Apart i j t x ∧ t ≤ minDist (x i) (x j) ∧ minDist (x i) (x j) < u := by
  rw [← and_assoc]
  refine and_congr_left' ⟨fun h ↦ ⟨fun k l hkl _ _ ↦ h k l hkl, h i j hij⟩, fun h k l hkl ↦ ?_⟩
  by_cases h1 : (k, l) = (i, j)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact h.2
  · by_cases h2 : (k, l) = (j, i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rw [minDist_comm]
      exact h.2
    · exact h.1 k l hkl h1 h2

/-- The configurations that a growth of the diameter from `t` to `u` excludes: the sum over the
pairs, up to the configurations with two pairs in the shell. -/
private theorem abs_volume_sub_sum_le {N : ℕ} {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) :
    |volume.real {x : Configuration 2 N 1 | NoOverlap t x} -
        volume.real {x : Configuration 2 N 1 | NoOverlap u x} -
          ∑ p ∈ pairs N, shellVolume p.1 p.2 t t u| ≤
      #(pairs N) * (#(pairs N) * (2 * Real.pi * u * (u - t)) ^ 2) := by
  classical
  let A : Fin N × Fin N → Set (Configuration 2 N 1) := fun p ↦
    {x | NoOverlap t x ∧ minDist (x p.1) (x p.2) < u}
  have hAv : ∀ p ∈ pairs N, volume.real (A p) = shellVolume p.1 p.2 t t u := by
    intro p hp
    rw [shellVolume]
    congr 1
    ext x
    exact noOverlap_lt_iff (mem_pairs.1 hp).ne t u x
  have hAm : ∀ p, MeasurableSet (A p) := fun p ↦ (measurableSet_noOverlap t).inter
    (isOpen_lt (f := fun x : Configuration 2 N 1 ↦ minDist (x p.1) (x p.2)) (by fun_prop)
      continuous_const).measurableSet
  have hunion : {x : Configuration 2 N 1 | NoOverlap t x} \ {x | NoOverlap u x} =
      ⋃ p ∈ pairs N, A p := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_iUnion, A, exists_prop]
    constructor
    · rintro ⟨h, h'⟩
      simp only [NoOverlap, not_forall, not_le] at h'
      obtain ⟨i, j, hij, hlt⟩ := h'
      rcases lt_or_gt_of_ne hij with h0 | h0
      · exact ⟨(i, j), mem_pairs.2 h0, h, hlt⟩
      · exact ⟨(j, i), mem_pairs.2 h0, h, by rwa [minDist_comm]⟩
    · rintro ⟨p, hp, h, hlt⟩
      exact ⟨h, fun h' ↦ (h' p.1 p.2 (mem_pairs.1 hp).ne).not_gt hlt⟩
  have hsub : {x : Configuration 2 N 1 | NoOverlap u x} ⊆ {x | NoOverlap t x} :=
    fun x h i j hij ↦ htu.trans (h i j hij)
  have hdiff : volume.real {x : Configuration 2 N 1 | NoOverlap t x} -
      volume.real {x : Configuration 2 N 1 | NoOverlap u x} = volume.real (⋃ p ∈ pairs N, A p) := by
    rw [← hunion, measureReal_sdiff hsub (measurableSet_noOverlap u)]
  have htwo : ∀ p ∈ pairs N, ∀ q ∈ pairs N, p ≠ q →
      volume.real (A p ∩ A q) ≤ (2 * Real.pi * u * (u - t)) ^ 2 := by
    intro p hp q hq hpq
    refine le_trans ?_ (pow_le_pow_left₀ measureReal_nonneg (volume_ring_le ht htu) 2)
    rw [← volume_two_pairs (mem_pairs.1 hp) (mem_pairs.1 hq) hpq]
    refine measureReal_mono ?_
    rintro x ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1 _ _ (mem_pairs.1 hp).ne, h2⟩, h1 _ _ (mem_pairs.1 hq).ne, h4⟩
  let B : Fin N × Fin N → Set (Configuration 2 N 1) := fun p ↦ A p \ ⋃ q ∈ (pairs N).erase p, A q
  have hB : ∑ p ∈ pairs N, volume.real (B p) ≤ volume.real (⋃ p ∈ pairs N, A p) := by
    rw [← measureReal_biUnion_finset]
    · exact measureReal_mono (Set.iUnion₂_mono fun p _ ↦ Set.sdiff_subset) (measure_ne_top _ _)
    · intro p hp q hq hpq
      rw [Function.onFun, Set.disjoint_left]
      rintro x ⟨-, h1⟩ ⟨h2, -⟩
      exact h1 (Set.mem_biUnion (mem_coe.2 (mem_erase.2 ⟨hpq.symm, hq⟩)) h2)
    · exact fun p _ ↦ (hAm p).diff (Finset.measurableSet_biUnion _ fun q _ ↦ hAm q)
  have hAB : ∀ p ∈ pairs N, volume.real (A p) ≤
      volume.real (B p) + #(pairs N) * (2 * Real.pi * u * (u - t)) ^ 2 := by
    intro p hp
    have h1 : A p ⊆ B p ∪ ⋃ q ∈ (pairs N).erase p, A p ∩ A q := by
      intro x hx
      by_cases h : x ∈ ⋃ q ∈ (pairs N).erase p, A q
      · obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.1 h
        exact .inr (Set.mem_iUnion₂.2 ⟨q, hq, hx, hxq⟩)
      · exact .inl ⟨hx, h⟩
    refine (measureReal_mono h1).trans ((measureReal_union_le _ _).trans ?_)
    gcongr
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ _q ∈ (pairs N).erase p, (2 * Real.pi * u * (u - t)) ^ 2 :=
          sum_le_sum fun q hq ↦ htwo p hp q (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact erase_subset _ _
  have hsum := sum_le_sum hAB
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have hup := measureReal_biUnion_finset_le (μ := volume) (pairs N) A
  have hpos : 0 ≤ (#(pairs N) : ℝ) * (#(pairs N) * (2 * Real.pi * u * (u - t)) ^ 2) := by positivity
  rw [hdiff, ← sum_congr rfl hAv, abs_le]
  constructor <;> linarith

/-- Between the diameters `t ≤ u` near `δ`, the volume of the shells is the length `u - t` times the
sum of the contact volumes, up to a small multiple of `u - t`. -/
private theorem eventually_shells {N : ℕ} {δ : ℝ} (hδ : 0 < δ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (δ, δ), q.1 ≤ q.2 →
      |∑ p ∈ pairs N, shellVolume p.1 p.2 q.1 q.1 q.2 -
        (∑ p ∈ pairs N, contactVolume p.1 p.2 δ) * (q.2 - q.1)| ≤ η * (q.2 - q.1) := by
  have hη' : 0 < η / (#(pairs N) + 1) := by positivity
  have h1 : ∀ p ∈ pairs N, ∀ᶠ q : ℝ × ℝ in 𝓝 (δ, δ), q.1 ≤ q.2 →
      |shellVolume p.1 p.2 q.1 q.1 q.2 - contactVolume p.1 p.2 δ * (q.2 - q.1)| ≤
        η / (#(pairs N) + 1) * (q.2 - q.1) := by
    intro p hp
    obtain ⟨ρ, hρ, h⟩ := exists_shellVolume_close (mem_pairs.1 hp).ne hδ hη'
    filter_upwards [Metric.ball_mem_nhds (δ, δ) hρ] with q hq hle
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq
    exact h _ _ _ hq.1 hq.1 hq.2 hle
  filter_upwards [(Finset.eventually_all _).2 h1] with q hq hle
  have h0 : 0 ≤ q.2 - q.1 := sub_nonneg.2 hle
  rw [sum_mul, ← sum_sub_distrib]
  calc _ ≤ ∑ p ∈ pairs N, η / (#(pairs N) + 1) * (q.2 - q.1) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ hq p hp hle)
    _ = #(pairs N) / (#(pairs N) + 1) * (η * (q.2 - q.1)) := by
        rw [sum_const, nsmul_eq_mul]
        ring
    _ ≤ 1 * (η * (q.2 - q.1)) := by
        gcongr
        rw [div_le_one (by positivity)]
        exact le_add_of_nonneg_right zero_le_one
    _ = _ := one_mul _

/-- The volume of the configurations without overlap has a derivative with respect to the
diameter. -/
private theorem hasDerivAt_volume_noOverlap (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (fun t ↦ volume.real {x : Configuration 2 N 1 | NoOverlap t x})
      (-∑ p ∈ pairs N, contactVolume p.1 p.2 δ) δ := by
  set c := ∑ p ∈ pairs N, contactVolume p.1 p.2 δ
  set z : ℝ → ℝ := fun t ↦ volume.real {x : Configuration 2 N 1 | NoOverlap t x}
  have key : ∀ η > 0, ∀ᶠ q : ℝ × ℝ in 𝓝 (δ, δ), q.1 ≤ q.2 →
      |z q.1 - z q.2 - c * (q.2 - q.1)| ≤ η * (q.2 - q.1) := by
    intro η hη
    have h2 : Tendsto (fun q : ℝ × ℝ ↦
        #(pairs N) * (#(pairs N) * ((2 * Real.pi * q.2) ^ 2 * (q.2 - q.1)))) (𝓝 (δ, δ)) (𝓝 0) := by
      have : Continuous fun q : ℝ × ℝ ↦
        (#(pairs N) : ℝ) * (#(pairs N) * ((2 * Real.pi * q.2) ^ 2 * (q.2 - q.1))) := by fun_prop
      simpa using this.tendsto (δ, δ)
    filter_upwards [eventually_shells (N := N) hδ (half_pos hη),
      h2.eventually_lt_const (half_pos hη), continuous_fst.continuousAt.eventually_const_lt hδ]
      with q h3 h4 h5 hle
    have h0 : 0 ≤ q.2 - q.1 := sub_nonneg.2 hle
    have h6 := abs_volume_sub_sum_le (N := N) h5 hle
    have h7 := mul_le_mul_of_nonneg_right h4.le h0
    have h8 : (#(pairs N) : ℝ) * (#(pairs N) * (2 * Real.pi * q.2 * (q.2 - q.1)) ^ 2) =
        #(pairs N) * (#(pairs N) * ((2 * Real.pi * q.2) ^ 2 * (q.2 - q.1))) * (q.2 - q.1) := by ring
    rw [h8] at h6
    have h9 := abs_add_le (z q.1 - z q.2 - ∑ p ∈ pairs N, shellVolume p.1 p.2 q.1 q.1 q.2)
      (∑ p ∈ pairs N, shellVolume p.1 p.2 q.1 q.1 q.2 - c * (q.2 - q.1))
    rw [sub_add_sub_cancel] at h9
    linarith [h3 hle]
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  have hl : Tendsto (fun x : ℝ ↦ (x, δ)) (𝓝 δ) (𝓝 (δ, δ)) :=
    Continuous.tendsto (f := fun x : ℝ ↦ (x, δ)) (by fun_prop) δ
  have hr : Tendsto (fun x : ℝ ↦ (δ, x)) (𝓝 δ) (𝓝 (δ, δ)) :=
    Continuous.tendsto (f := fun x : ℝ ↦ (δ, x)) (by fun_prop) δ
  filter_upwards [hl.eventually (key η hη), hr.eventually (key η hη)] with x h1 h2
  simp only [smul_eq_mul, Real.norm_eq_abs]
  rcases le_total x δ with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    convert h1 h using 2 <;> ring
  · rw [abs_of_nonneg (sub_nonneg.2 h), ← abs_neg]
    convert h2 h using 2
    ring

/-- The density near the surface of a particle has a limit at the surface. -/
private theorem tendsto_densityNearContact_unit (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (densityNearContact N δ 1) (𝓝[>] 0) (𝓝 (2 * (∑ p ∈ pairs N, contactVolume p.1 p.2 δ) /
      configurationIntegral N δ 1 / (N * (2 * Real.pi * δ)))) := by
  set c := ∑ p ∈ pairs N, contactVolume p.1 p.2 δ
  have h1 : Tendsto (fun ε ↦ (∑ p ∈ pairs N, shellVolume p.1 p.2 δ δ (δ + ε)) / ε) (𝓝[>] 0)
      (𝓝 c) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hr : Tendsto (fun ε : ℝ ↦ (δ, δ + ε)) (𝓝[>] 0) (𝓝 (δ, δ)) := by
      have : Continuous fun ε : ℝ ↦ (δ, δ + ε) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hr.eventually (eventually_shells hδ (half_pos hη)), self_mem_nhdsWithin]
      with ε h2 (hε : 0 < ε)
    have h3 := h2 (by simpa using hε.le)
    simp only [add_sub_cancel_left] at h3
    rw [Real.dist_eq, div_sub' hε.ne', abs_div, abs_of_pos hε, div_lt_iff₀ hε, mul_comm ε]
    exact h3.trans_lt (by gcongr; exact half_lt_self hη)
  have h2 : Tendsto (fun ε : ℝ ↦ (2 * Real.pi * δ + Real.pi * ε)⁻¹) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * δ)⁻¹) := by
    have : Continuous fun ε : ℝ ↦ 2 * Real.pi * δ + Real.pi * ε := by fun_prop
    refine Tendsto.inv₀ ?_ (by positivity)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 := (((h1.const_mul 2).div_const (configurationIntegral N δ 1)).div_const (N : ℝ)).mul h2
  rw [← div_eq_mul_inv, div_div _ (N : ℝ)] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hs : ∑ p ∈ pairs N, volume.real {x : Configuration 2 N 1 |
      NoOverlap δ x ∧ minDist (x p.1) (x p.2) < δ + ε} =
        ∑ p ∈ pairs N, shellVolume p.1 p.2 δ δ (δ + ε) := by
    refine sum_congr rfl fun p hp ↦ ?_
    simp only [noOverlap_lt_iff (mem_pairs.1 hp).ne]
    rfl
  have hr : Real.pi * (δ + ε) ^ 2 - Real.pi * δ ^ 2 = ε * (2 * Real.pi * δ + Real.pi * ε) := by ring
  rw [densityNearContact_eq, hs, hr, ← div_eq_mul_inv]
  field_simp

/-- **The derivative of the volume of the configurations without overlap**: in the unit square it is
`- π δ N n z(δ)`, where `n` is the limit of the density of the other particles at the surface of a
particle, for the area of the full ring in the Euclidean plane (`densityNearContact`). -/
theorem exists_hasDerivAt_volume_noOverlap (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hz : 0 < configurationIntegral N δ 1) :
    ∃ n, Tendsto (densityNearContact N δ 1) (𝓝[>] 0) (𝓝 n) ∧
      HasDerivAt (fun t ↦ configurationIntegral N t 1)
        (-(Real.pi * δ * N * n * configurationIntegral N δ 1)) δ := by
  refine ⟨_, tendsto_densityNearContact_unit N hδ, ?_⟩
  have h : HasDerivAt (fun t ↦ configurationIntegral N t 1)
      (-∑ p ∈ pairs N, contactVolume p.1 p.2 δ) δ := by
    simp only [configurationIntegral, volume_allowedRegion]
    exact hasDerivAt_volume_noOverlap N hδ
  refine h.congr_deriv (congrArg Neg.neg ?_)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [pairs]
  · field_simp

end Metropolis1953.PeriodicSquare
