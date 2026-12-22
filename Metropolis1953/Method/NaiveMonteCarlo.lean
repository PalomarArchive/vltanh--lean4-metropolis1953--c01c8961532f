module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw
public import Metropolis1953.Defs

/-! # Section II: the Monte Carlo method with random configurations

Each particle is put at a random position, and the configuration gets the weight `exp (-E / kT)` (p.
5). For close-packed configurations the weight is very small with high probability; for rigid
spheres, it is zero except with a probability that is bounded here. -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory ProbabilityTheory Filter Topology

variable {D N : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The law of a random configuration: every particle has the uniform distribution on the square,
independently of the others. -/
noncomputable def uniformConfiguration (D N : ℕ) (L : ℝ) [Fact (0 < L)] :
    Measure (Configuration D N L) :=
  volume[|Set.univ]

omit [Fact (0 < L)] in
@[fun_prop]
private lemma measurable_minDist {α : Type*} [MeasurableSpace α] {f g : α → Fin D → AddCircle L}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x ↦ minDist (f x) (g x) := by
  unfold minDist
  fun_prop

omit [Fact (0 < L)] in
private lemma measurable_energy {V : ℝ → ℝ} (hV : Measurable V) :
    Measurable (energy V : Configuration D N L → ℝ) := by
  unfold energy
  fun_prop

private lemma volume_univ_ne_zero : volume (Set.univ : Set (Configuration D N L)) ≠ 0 :=
  isOpen_univ.measure_ne_zero _ Set.univ_nonempty

private instance isProbabilityMeasure_uniformConfiguration :
    IsProbabilityMeasure (uniformConfiguration D N L) :=
  cond_isProbabilityMeasure volume_univ_ne_zero

/-- The canonical average is a quotient of means for the uniform law. -/
private lemma canonicalAverage_eq_uniform (V : ℝ → ℝ) (kT : ℝ) (F : Configuration D N L → ℝ) :
    canonicalAverage V kT F =
      (∫ x, F x * Real.exp (-energy V x / kT) ∂uniformConfiguration D N L) /
        ∫ x, Real.exp (-energy V x / kT) ∂uniformConfiguration D N L := by
  have h : ((volume (Set.univ : Set (Configuration D N L)))⁻¹).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr
      ⟨ENNReal.inv_ne_zero.mpr (measure_ne_top _ _), ENNReal.inv_ne_top.mpr volume_univ_ne_zero⟩
  simp only [uniformConfiguration, ProbabilityTheory.cond, Measure.restrict_univ,
    integral_smul_measure, smul_eq_mul]
  rw [mul_div_mul_left _ _ h, canonicalAverage]

/-- The strong law of large numbers for the means of an integrable function over independent random
points. -/
private lemma tendsto_mean {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hfi : Integrable f μ) :
    ∀ᵐ X ∂Measure.infinitePi fun _ : ℕ ↦ μ,
      Tendsto (fun M : ℕ ↦ (∑ j ∈ range M, f (X j)) / M) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hmp (j : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j
  have hind : iIndepFun (fun j (X : ℕ → α) ↦ f (X j)) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ f) fun _ ↦ hf
  have h := strong_law_ae_real (fun j (X : ℕ → α) ↦ f (X j))
    ((hmp 0).integrable_comp_of_integrable hfi)
    (fun i j hij ↦ hind.indepFun hij)
    (fun j ↦ IdentDistrib.comp ⟨(hmp j).measurable.aemeasurable,
      (hmp 0).measurable.aemeasurable, (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩ hf)
  have hint : ∫ X : ℕ → α, f (X 0) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) = ∫ x, f x ∂μ := by
    have h' := integral_map (μ := Measure.infinitePi fun _ : ℕ ↦ μ)
      (hmp 0).measurable.aemeasurable (f := f) hf.aestronglyMeasurable
    rw [(hmp 0).map_eq] at h'
    exact h'.symm
  simpa only [hint] using h

/-- **The naive method** (`II:naive`), p. 5: the average of `F` over independent random
configurations with the weights `exp (-E / kT)` tends to the canonical average, for a potential that
is bounded from below at bounded distances and a function `F` that has a canonical average. -/
theorem naive_method {V : ℝ → ℝ} (hV : Measurable V) 
    (hbelow : ∀ R, BddBelow (V '' Set.Icc 0 R)) {kT : ℝ} (hkT : 0 < kT)
    {F : Configuration D N L → ℝ} (hF : Measurable F)
    (hFi : Integrable fun x : Configuration D N L ↦ F x * Real.exp (-energy V x / kT)) :
    ∀ᵐ X ∂Measure.infinitePi fun _ : ℕ ↦ uniformConfiguration D N L,
      Tendsto (fun M : ℕ ↦ (∑ j ∈ range M, F (X j) * Real.exp (-energy V (X j) / kT)) /
        ∑ j ∈ range M, Real.exp (-energy V (X j) / kT)) atTop (𝓝 (canonicalAverage V kT F)) := by
  obtain ⟨c, hc⟩ := hbelow √(∑ _k : Fin D, (|L| / 2) ^ 2)
  have hc (a b : Fin D → AddCircle L) : c ≤ V (minDist a b) :=
    hc ⟨_, ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (sum_le_sum fun k _ ↦ by
      gcongr
      exact AddCircle.norm_le_half_period L (Fact.out : 0 < L).ne')⟩, rfl⟩
  have hE := measurable_energy (D := D) (N := N) (L := L) hV
  have hw : Measurable fun x : Configuration D N L ↦ Real.exp (-energy V x / kT) := by fun_prop
  obtain ⟨B, hB⟩ : ∃ B, ∀ x : Configuration D N L, |Real.exp (-energy V x / kT)| ≤ B := by
    refine ⟨Real.exp (-(1 / 2 * ∑ i : Fin N, ∑ j : Fin N with j ≠ i, c) / kT), fun x ↦ ?_⟩
    rw [Real.abs_exp]
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ?_) hkT.le)
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hc _ _) (by norm_num)
  have h₁ := tendsto_mean (uniformConfiguration D N L) (hF.mul hw) <| by
    rw [uniformConfiguration, ProbabilityTheory.cond, Measure.restrict_univ]
    exact hFi.smul_measure (ENNReal.inv_ne_top.mpr volume_univ_ne_zero)
  have h₂ := tendsto_mean (uniformConfiguration D N L) hw
    (.of_bound hw.aestronglyMeasurable B (.of_forall hB))
  have hpos : 0 < ∫ x, Real.exp (-energy V x / kT) ∂uniformConfiguration D N L :=
    integral_exp_pos (.of_bound hw.aestronglyMeasurable B (.of_forall hB))
  filter_upwards [h₁, h₂] with X h₁ h₂
  rw [canonicalAverage_eq_uniform]
  refine (h₁.div h₂ hpos.ne').congr' ?_
  filter_upwards [eventually_ne_atTop 0] with M hM
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hM) _ _

section Excluded

omit [Fact (0 < L)] in
/-- The minimum distance is the Euclidean distance of the pairs of points on the circle. -/
private lemma minDist_eq_dist (a b : Fin D → AddCircle L) :
    minDist a b = dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) := by
  rw [PiLp.dist_eq_of_L2]
  simp only [minDist, dist_eq_norm]

omit [Fact (0 < L)] in
private lemma minDist_comm (a b : Fin D → AddCircle L) : minDist a b = minDist b a := by
  simp only [minDist_eq_dist, dist_comm]

omit [Fact (0 < L)] in
private lemma minDist_triangle (a b c : Fin D → AddCircle L) :
    minDist a c ≤ minDist a b + minDist b c := by
  simp only [minDist_eq_dist]
  exact dist_triangle _ _ _

/-- The area of a disc of the plane. -/
private lemma volume_disc {r : ℝ} (hr : 0 ≤ r) :
    volume {y : Fin 2 → ℝ | √(∑ k, y k ^ 2) < r} = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have h := (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    (Metric.isOpen_ball (x := 0) (ε := r)).measurableSet.nullMeasurableSet
  rw [EuclideanSpace.volume_ball_fin_two] at h
  convert h using 1
  · congr 1
    ext y
    simp [EuclideanSpace.norm_eq]
  · rw [← ENNReal.ofReal_pow hr, mul_comm, ENNReal.ofReal_mul (by positivity)]

/-- The disc of radius `r ≤ L / 2` is embedded in the periodic square of side `L`: its area is that
of a disc of the plane. -/
private lemma volume_minDist_lt {r : ℝ} (hr : 0 ≤ r) (hrL : r ≤ L / 2) (c : Fin 2 → AddCircle L) :
    volume {y : Fin 2 → AddCircle L | minDist y c < r} = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hL : 0 < L := Fact.out
  have hmeas (c : Fin 2 → AddCircle L) :
      MeasurableSet {y : Fin 2 → AddCircle L | minDist y c < r} :=
    measurableSet_lt (by fun_prop) measurable_const
  have h₁ : {y : Fin 2 → AddCircle L | minDist y c < r} =
      (fun y ↦ y - c) ⁻¹' {y | minDist y 0 < r} := by
    ext y
    simp [minDist]
  have h₂ := measurePreserving_pi _ _ fun _ : Fin 2 ↦ AddCircle.measurePreserving_mk L (-(L / 2))
  rw [h₁, (measurePreserving_sub_right volume c).measure_preimage (hmeas 0).nullMeasurableSet,
    ← volume_disc hr, volume_pi, ← h₂.measure_preimage (hmeas 0).nullMeasurableSet,
    ← Measure.restrict_pi_pi, Measure.restrict_apply (h₂.measurable (hmeas 0)), ← volume_pi]
  congr 1
  have habs {t : ℝ} (ht : |t| ≤ L / 2) : ‖(t : AddCircle L)‖ = |t| :=
    (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr (by rwa [abs_of_pos hL])
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, minDist,
    Pi.zero_apply, sub_zero]
  constructor
  · rintro ⟨h, hy⟩
    have hy' (k : Fin 2) : ‖(y k : AddCircle L)‖ = |y k| :=
      habs (abs_le.mpr ⟨(hy k).1.le, by linarith [(hy k).2]⟩)
    simpa only [hy', sq_abs] using h
  · intro h
    have hy (k : Fin 2) : |y k| < r := by
      refine lt_of_le_of_lt ?_ h
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (single_le_sum (f := fun k ↦ y k ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ k))
    refine ⟨?_, fun k ↦ ?_⟩
    · have hy' (k : Fin 2) : ‖(y k : AddCircle L)‖ = |y k| := habs ((hy k).le.trans hrL)
      simpa only [hy', sq_abs] using h
    · have := abs_lt.mp (hy k)
      exact ⟨by linarith, by linarith⟩

private lemma volume_univ_square :
    volume (Set.univ : Set (Fin 2 → AddCircle L)) = ENNReal.ofReal (L ^ 2) := by
  have hL : 0 < L := Fact.out
  simp [volume_pi, Measure.pi_univ, AddCircle.measure_univ, ENNReal.ofReal_pow hL.le]

/-- The discs of radius `d₀ / 2` around the centres of `N` spheres that do not overlap are disjoint,
and the centre of a further sphere is in none of them. -/
private lemma volume_free_le {d₀ : ℝ} (hd : 0 < d₀) (hdL : d₀ ≤ L) {c : Configuration 2 N L}
    (hc : NoOverlap d₀ c) : volume {y : Fin 2 → AddCircle L | ∀ i, d₀ ≤ minDist y (c i)} ≤
      ENNReal.ofReal (L ^ 2 - N * (Real.pi * d₀ ^ 2 / 4)) := by
  let B (i : Fin N) : Set (Fin 2 → AddCircle L) := {y | minDist y (c i) < d₀ / 2}
  have hB (i : Fin N) : MeasurableSet (B i) := measurableSet_lt (by fun_prop) measurable_const
  have hdisj : Pairwise (Function.onFun Disjoint B) := fun i j hij ↦ by
    refine Set.disjoint_left.mpr fun y hi hj ↦ ?_
    have h₁ := minDist_triangle (c i) y (c j)
    rw [minDist_comm (c i) y] at h₁
    have h₂ : minDist y (c i) < d₀ / 2 := hi
    have h₃ : minDist y (c j) < d₀ / 2 := hj
    linarith [hc i j hij]
  have hU : volume (⋃ i, B i) = ENNReal.ofReal (N * (Real.pi * d₀ ^ 2 / 4)) := by
    rw [measure_iUnion hdisj hB, tsum_fintype]
    simp only [B, volume_minDist_lt (half_pos hd).le (div_le_div_of_nonneg_right hdL two_pos.le)]
    rw [sum_const, card_univ, Fintype.card_fin, ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ENNReal.ofReal_natCast, nsmul_eq_mul]
    ring_nf
  calc volume {y : Fin 2 → AddCircle L | ∀ i, d₀ ≤ minDist y (c i)}
      ≤ volume (⋃ i, B i)ᶜ := by
        refine measure_mono fun y hy ↦ ?_
        simp only [B, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt]
        exact fun i ↦ (half_le_self hd.le).trans (hy i)
    _ = _ := by
        rw [measure_compl (.iUnion hB) (measure_ne_top _ _), hU, volume_univ_square,
          ENNReal.ofReal_sub _ (by positivity)]

omit [Fact (0 < L)] in
private lemma measurableSet_noOverlap (d₀ : ℝ) :
    MeasurableSet {x : Configuration D N L | NoOverlap d₀ x} := by
  simp only [NoOverlap, Set.ofPred_forall]
  exact .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦
    measurableSet_le measurable_const (by fun_prop)

/-- A further sphere has its centre outside the discs around the centres of the others. -/
private lemma volume_noOverlap_succ_le {d₀ : ℝ} (hd : 0 < d₀) (hdL : d₀ ≤ L) :
    volume {x : Configuration 2 (N + 1) L | NoOverlap d₀ x} ≤
      ENNReal.ofReal (L ^ 2 - N * (Real.pi * d₀ ^ 2 / 4)) *
        volume {x : Configuration 2 N L | NoOverlap d₀ x} := by
  let T : Set ((Fin 2 → AddCircle L) × Configuration 2 N L) :=
    {z | NoOverlap d₀ z.2 ∧ ∀ i, d₀ ≤ minDist z.1 (z.2 i)}
  have hT : MeasurableSet T := by
    have h : MeasurableSet {z : (Fin 2 → AddCircle L) × Configuration 2 N L |
        ∀ i, d₀ ≤ minDist z.1 (z.2 i)} := by
      simp only [Set.ofPred_forall]
      exact .iInter fun i ↦ measurableSet_le measurable_const (by fun_prop)
    exact (measurable_snd (measurableSet_noOverlap d₀)).inter h
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Fin 2 → AddCircle L) 0
  have he : MeasurePreserving e :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ Fin 2 → AddCircle L) 0
  calc volume {x : Configuration 2 (N + 1) L | NoOverlap d₀ x}
      ≤ volume (e ⁻¹' T) :=
        measure_mono fun x hx ↦ ⟨fun i j hij ↦ hx _ _ ((Fin.succAbove_right_injective).ne hij),
          fun i ↦ hx _ _ (Fin.succAbove_ne 0 i).symm⟩
    _ = volume T := he.measure_preimage hT.nullMeasurableSet
    _ = ∫⁻ x, volume ((fun y ↦ (y, x)) ⁻¹' T) := by
        rw [Measure.volume_eq_prod, Measure.prod_apply_symm hT]
    _ ≤ ∫⁻ x, Set.indicator {x : Configuration 2 N L | NoOverlap d₀ x}
          (fun _ ↦ ENNReal.ofReal (L ^ 2 - N * (Real.pi * d₀ ^ 2 / 4))) x := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : NoOverlap d₀ x
        · rw [Set.indicator_of_mem (by exact hx)]
          refine (measure_mono ?_).trans (volume_free_le hd hdL hx)
          exact fun y hy ↦ hy.2
        · have : (fun y ↦ (y, x)) ⁻¹' T = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ hx hy.1
          rw [this, measure_empty]
          exact zero_le
    _ = _ := lintegral_indicator_const (measurableSet_noOverlap d₀) _

/-- The volume of the configurations without overlap, with one factor for each sphere. -/
private lemma volume_noOverlap_le {d₀ : ℝ} (hd : 0 < d₀) (hdL : d₀ ≤ L) (N : ℕ) :
    volume {x : Configuration 2 N L | NoOverlap d₀ x} ≤
      ∏ i ∈ range N, ENNReal.ofReal (L ^ 2 - i * (Real.pi * d₀ ^ 2 / 4)) := by
  induction N with
  | zero =>
    refine (measure_mono (Set.subset_univ _)).trans_eq ?_
    simp [volume_pi]
  | succ N ih =>
    rw [prod_range_succ, mul_comm]
    exact (volume_noOverlap_succ_le hd hdL).trans (mul_le_mul_right ih _)

end Excluded

/-- **The naive method is not practical** (`II:naive-impractical`), p. 5, for rigid spheres: a
random configuration has no overlap with a probability of at most `∏_{i<N} (1 - i π d₀² / 4 L²)`.
Each sphere excludes the disc of radius `d₀` around its centre for the centres of the others. The
bound counts the discs of diameter `d₀`, which are disjoint. -/
theorem noOverlap_le {d₀ : ℝ} (hd : 0 < d₀) (hdL : d₀ ≤ L) :
    (uniformConfiguration 2 N L).real {x | NoOverlap d₀ x} ≤
      ∏ i ∈ range N, max 0 (1 - i * (Real.pi * d₀ ^ 2 / (4 * L ^ 2))) := by
  have hL : 0 < L := Fact.out
  have hL' : ENNReal.ofReal (L ^ 2) ≠ 0 := by simpa using hL.ne'
  have huniv : volume (Set.univ : Set (Configuration 2 N L)) = ENNReal.ofReal (L ^ 2) ^ N := by
    rw [volume_pi, Measure.pi_univ, prod_const, volume_univ_square, card_univ, Fintype.card_fin]
  have h : uniformConfiguration 2 N L {x | NoOverlap d₀ x} ≤
      ∏ i ∈ range N, ENNReal.ofReal (1 - i * (Real.pi * d₀ ^ 2 / (4 * L ^ 2))) := by
    rw [uniformConfiguration, cond_apply .univ, Set.univ_inter, huniv]
    refine (mul_le_mul_right (volume_noOverlap_le hd hdL N) _).trans_eq ?_
    have hi (i : ℕ) : ENNReal.ofReal (L ^ 2 - i * (Real.pi * d₀ ^ 2 / 4)) =
        ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (1 - i * (Real.pi * d₀ ^ 2 / (4 * L ^ 2))) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    simp only [hi, prod_mul_distrib, prod_const, card_range]
    rw [← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ hL')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), one_mul]
  refine (ENNReal.toReal_mono (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top) h).trans_eq ?_
  simp only [ENNReal.toReal_prod, ENNReal.toReal_ofReal', max_comm]

/-- The bound `1 - x ≤ exp (-x - x² / 2)` for the factors of the product. -/
private lemma max_one_sub_le_exp {x : ℝ} (hx : 0 ≤ x) :
    max 0 (1 - x) ≤ Real.exp (-(x + x ^ 2 / 2)) := by
  refine max_le (Real.exp_pos _).le ?_
  rcases le_or_gt 1 x with h | h
  · exact (sub_nonpos.mpr h).trans (Real.exp_pos _).le
  · have hs := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, h⟩)
    have hle := sum_le_hasSum (range 2) (fun n _ ↦ by positivity) hs
    rw [sum_range_succ, sum_range_one] at hle
    norm_num at hle
    rw [← Real.exp_log (sub_pos.mpr h)]
    exact Real.exp_le_exp.mpr (by linarith)

private lemma sum_range_cast (n : ℕ) : ∑ i ∈ range n, (i : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_cast (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- For the paper's system of 224 spheres in the unit square, with the diameter
`d₀ = (1 - 2^(ν - 8)) / 14` and `ν ≤ 7`, the probability is less than `10⁻¹¹`
(`II:naive-impractical`). -/
theorem noOverlap_lt {ν : ℝ} (hν : ν ≤ 7) :
    (uniformConfiguration 2 224 1).real {x | NoOverlap ((1 - 2 ^ (ν - 8)) / 14) x} < 1e-11 := by
  have h₁ : (2 : ℝ) ^ (ν - 8) ≤ 1 / 2 := by
    calc (2 : ℝ) ^ (ν - 8) ≤ 2 ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
  have h₂ : (0 : ℝ) < 2 ^ (ν - 8) := by positivity
  generalize (2 : ℝ) ^ (ν - 8) = t at h₁ h₂
  have hd : 1 / 28 ≤ (1 - t) / 14 := by linarith
  have hπ := Real.pi_gt_d4
  have hf : 3.1415 / 3136 ≤ Real.pi * ((1 - t) / 14) ^ 2 / (4 * 1 ^ 2) := by nlinarith
  refine (noOverlap_le (by linarith) (by linarith)).trans_lt ?_
  calc ∏ i ∈ range 224, max 0 (1 - (i : ℝ) * (Real.pi * ((1 - t) / 14) ^ 2 / (4 * 1 ^ 2)))
      ≤ ∏ i ∈ range 224, Real.exp (-(i * (3.1415 / 3136) + (i * (3.1415 / 3136)) ^ 2 / 2)) := by
        refine prod_le_prod₀ (fun _ _ ↦ le_max_left _ _) fun i _ ↦ ?_
        refine le_trans ?_ (max_one_sub_le_exp (by positivity))
        gcongr
    _ = Real.exp (-(24976 * (3.1415 / 3136) + 3721424 * (3.1415 / 3136) ^ 2 / 2)) := by
        rw [← Real.exp_sum]
        simp only [mul_pow, sum_neg_distrib, sum_add_distrib, ← sum_div, ← sum_mul, sum_range_cast,
          sum_range_sq_cast]
        norm_num
    _ ≤ Real.exp (-(26 : ℕ)) := Real.exp_le_exp.mpr (by norm_num)
    _ < 1e-11 := by
        rw [Real.exp_neg, ← Real.exp_one_pow]
        refine (inv_lt_comm₀ (by positivity) (by norm_num)).mpr ?_
        refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 26)
        norm_num

end Metropolis1953
