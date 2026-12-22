module

public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Metropolis1953.Basic.RandomMaps

/-! # Averages of integrable functions of iterated random maps

The law of large numbers for functions that are integrable for the stationary law. The maximal
ergodic theorem gives the convergence of the averages from almost every point for the stationary
law, from the case of bounded functions, `RandomMaps.ae_tendsto_average`. By Doeblin's theorem,
`RandomMaps.exists_geometric_bound`, the trajectory of every point almost surely leaves each null
set of the stationary law, so the averages converge from every point. -/

@[expose] public section

namespace RandomMaps

open MeasureTheory Finset Filter Topology

variable {X U : Type*}

private theorem sum_Icc_add (g : ℕ → ℝ) (a b : ℕ) :
    ∑ j ∈ Icc 1 (a + b), g j = ∑ j ∈ Icc 1 a, g j + ∑ j ∈ Icc 1 b, g (a + j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
      add_assoc, add_assoc]

/-- The first terms of a sequence do not count for the limit of its averages. -/
private theorem tendsto_average_of_add {g : ℕ → ℝ} {c : ℝ} (k : ℕ)
    (h : Tendsto (fun M : ℕ ↦ (∑ j ∈ Icc 1 M, g (k + j)) / M) atTop (𝓝 c)) :
    Tendsto (fun M : ℕ ↦ (∑ j ∈ Icc 1 M, g j) / M) atTop (𝓝 c) := by
  rw [← tendsto_add_atTop_iff_nat k]
  have h₁ : Tendsto (fun M : ℕ ↦ (∑ j ∈ Icc 1 k, g j) / ((M + k : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat k)
  have h₂ := h₁.add (h.mul (tendsto_natCast_div_add_atTop (k : ℝ)))
  rw [zero_add, mul_one] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [add_comm M k, sum_Icc_add]
  push_cast
  field_simp
  ring

/-- The steps after the first `k` start from the point reached, with the random numbers that
follow. -/
theorem trajectory_add (f : ℕ → X → U → X) (x : X) (u : ℕ → U) (k n : ℕ) :
    trajectory f x u (k + n) =
      trajectory (fun j ↦ f (k + j)) (trajectory f x u k) (fun j ↦ u (k + j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, trajectory, ih, trajectory]

private theorem periodic_mul {f : ℕ → X → U → X} {p : ℕ} (hper : ∀ n, f (n + p) = f n) (k : ℕ) :
    (fun j ↦ f (k * p + j)) = f := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine Eq.trans (funext fun j ↦ ?_) ih
    rw [← hper (k * p + j)]
    congr 1
    ring

private theorem iterate_shift {f : ℕ → X → U → X} {p : ℕ} (hper : ∀ n, f (n + p) = f n)
    (z : X × (ℕ → U)) (k : ℕ) :
    (fun z : X × (ℕ → U) ↦ (trajectory f z.1 z.2 p, fun j ↦ z.2 (p + j)))^[k] z =
      (trajectory f z.1 z.2 (k * p), fun j ↦ z.2 (k * p + j)) := by
  induction k with
  | zero => simp [trajectory]
  | succ k ih =>
    have hf : (fun j ↦ f (k * p + j)) = f := periodic_mul hper k
    rw [Function.iterate_succ_apply', ih, add_mul, one_mul]
    ext
    · simp only
      rw [trajectory_add f z.1 z.2 (k * p) p, hf]
    · simp only [add_assoc]

variable [MeasurableSpace X] [MeasurableSpace U]

variable {f : ℕ → X → U → X} {p m : ℕ} {ν : Measure U} [IsProbabilityMeasure ν] {π : Measure X}
  [IsProbabilityMeasure π] {A : Set X} {φ : Measure X}

/-- The first of a sequence of independent random numbers is independent of the others, which have
the same law as the whole sequence. -/
theorem measurePreserving_head_tail (ν : Measure U) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun u : ℕ → U ↦ (u 0, fun j ↦ u (1 + j))) (Measure.infinitePi fun _ ↦ ν)
      (ν.prod (Measure.infinitePi fun _ ↦ ν)) := by
  have hm : Measurable fun u : ℕ → U ↦ (u 0, fun j ↦ u (1 + j)) := by fun_prop
  refine ⟨hm, ?_⟩
  have h := ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0).prod
    (.id (Measure.infinitePi fun _ : ℕ ↦ ν))).map_eq
  rw [← h]
  conv_lhs => rw [← (measurePreserving_glue ν 1).map_eq]
  rw [Measure.map_map hm (measurable_glue 1)]
  congr 1
  ext z
  · simp [glue]
  · simp [glue]

/-- For stationary maps, the pair of the point after `n` steps and the random numbers that follow
has the same law as the pair of the starting point and all random numbers. -/
theorem measurePreserving_shift (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2)
    (hπ : ∀ n B, MeasurableSet B → ∫⁻ x, ν {u | f n x u ∈ B} ∂π = π B) (n : ℕ) :
    MeasurePreserving
      (fun z : X × (ℕ → U) ↦ (trajectory f z.1 z.2 n, fun j ↦ z.2 (n + j)))
      (π.prod (Measure.infinitePi fun _ ↦ ν)) (π.prod (Measure.infinitePi fun _ ↦ ν)) := by
  induction n with
  | zero =>
    simp only [trajectory, zero_add]
    exact .id _
  | succ n ih =>
    have hstep : MeasurePreserving (fun z : X × U ↦ f n z.1 z.2) (π.prod ν) π := by
      refine ⟨hf n, Measure.ext fun B hB ↦ ?_⟩
      rw [Measure.map_apply (hf n) hB, Measure.prod_apply (hf n hB), ← hπ n B hB]
      rfl
    have h₁ := (MeasurePreserving.id π).prod (measurePreserving_head_tail ν)
    have h₂ := (measurePreserving_prodAssoc π ν (Measure.infinitePi fun _ : ℕ ↦ ν)).symm
      MeasurableEquiv.prodAssoc
    have h₃ := hstep.prod (.id (Measure.infinitePi fun _ : ℕ ↦ ν))
    convert (h₃.comp (h₂.comp h₁)).comp ih using 1
    ext z
    · simp [trajectory, MeasurableEquiv.prodAssoc]
    · simp [MeasurableEquiv.prodAssoc, add_assoc]

/-- The maximal inequality: the averages of a nonnegative function with a small integral are small,
all at the same time, with a large probability, when the starting point has the stationary law. -/
private theorem measure_exists_lt_average_le (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2)
    (hp : 0 < p) (hper : ∀ n, f (n + p) = f n)
    (hπ : ∀ n B, MeasurableSet B → ∫⁻ x, ν {u | f n x u ∈ B} ∂π = π B) {G : X → ℝ}
    (hG : Measurable G) (hG₀ : ∀ x, 0 ≤ G x) (hGi : Integrable G π) {a : ℝ} (ha : 0 < a) :
    (π.prod (Measure.infinitePi fun _ : ℕ ↦ ν))
        {z | ∃ M : ℕ, a < (∑ j ∈ Icc 1 M, G (trajectory f z.1 z.2 j)) / M} ≤
      ENNReal.ofReal ((p * ∫ x, G x ∂π) / a) := by
  set μ := π.prod (Measure.infinitePi fun _ : ℕ ↦ ν) with hμ
  set T : X × (ℕ → U) → X × (ℕ → U) :=
    fun z ↦ (trajectory f z.1 z.2 p, fun j ↦ z.2 (p + j)) with hT
  have hTm : MeasurePreserving T μ μ := measurePreserving_shift hf hπ p
  -- The points after `j` steps have the stationary law.
  have hlaw : ∀ j, MeasurePreserving (fun z : X × (ℕ → U) ↦ trajectory f z.1 z.2 j) μ π :=
    fun j ↦ measurePreserving_fst.comp (measurePreserving_shift hf hπ j)
  set G' : X × (ℕ → U) → ℝ := fun z ↦ ∑ j ∈ Icc 1 p, G (trajectory f z.1 z.2 j) with hG'
  have hint : ∀ j, Integrable (fun z : X × (ℕ → U) ↦ G (trajectory f z.1 z.2 j)) μ :=
    fun j ↦ (hlaw j).integrable_comp_of_integrable hGi
  have hG'i : Integrable G' μ := integrable_finsetSum _ fun j _ ↦ hint j
  have hG'₀ : ∀ z, 0 ≤ G' z := fun z ↦ Finset.sum_nonneg fun j _ ↦ hG₀ _
  have hG'int : ∫ z, ‖G' z‖ ∂μ = p * ∫ x, G x ∂π := by
    have h : ∀ j, ∫ z, G (trajectory f z.1 z.2 j) ∂μ = ∫ x, G x ∂π := fun j ↦ by
      rw [← (hlaw j).map_eq, integral_map (hlaw j).aemeasurable hG.aestronglyMeasurable]
    simp only [Real.norm_of_nonneg (hG'₀ _)]
    rw [hG', integral_finsetSum _ fun j _ ↦ hint j]
    simp [h]
  have hsum : ∀ (n : ℕ) (z : X × (ℕ → U)), birkhoffSum T (‖G' ·‖) n z =
      ∑ j ∈ Icc 1 (n * p), G (trajectory f z.1 z.2 j) := fun n z ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [birkhoffSum_succ_apply, ih, add_mul, one_mul, sum_Icc_add, Real.norm_of_nonneg (hG'₀ _),
        iterate_shift hper]
      simp only [hG', trajectory_add f z.1 z.2 (n * p), periodic_mul hper]
  have hsub : {z | ∃ M : ℕ, a < (∑ j ∈ Icc 1 M, G (trajectory f z.1 z.2 j)) / M} ⊆
      {z | a < birkhoffAverageSup T (‖G' ·‖) z} := by
    rintro z ⟨M, hM⟩
    refine lt_of_lt_of_le (b := ((birkhoffAverage ℝ T (‖G' ·‖) M z : ℝ) : EReal)) ?_
      (le_iSup (fun M ↦ ((birkhoffAverage ℝ T (‖G' ·‖) M z : ℝ) : EReal)) M)
    rw [EReal.coe_lt_coe_iff, birkhoffAverage, hsum, smul_eq_mul, inv_mul_eq_div]
    refine hM.trans_le ?_
    gcongr ?_ / _
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.le_mul_of_pos_right M hp)) fun _ _ _ ↦ hG₀ _
  refine (measure_mono hsub).trans ?_
  have h := mul_measureReal_lt_birkhoffAverageSup_le_norm μ hTm hG'i a
  rw [hG'int, ← le_div_iff₀' ha] at h
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h

/-- The averages of an integrable function converge from almost every starting point. -/
private theorem ae_prod_tendsto_average
    (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) (hp : 0 < p)
    (hper : ∀ n, f (n + p) = f n) (hA : MeasurableSet A) (hπA : π Aᶜ = 0)
    (hinv : ∀ n, ∀ x ∈ A, ∀ u, f n x u ∈ A)
    (hπ : ∀ n B, MeasurableSet B → ∫⁻ x, ν {u | f n x u ∈ B} ∂π = π B) (hm : 0 < m) (hφ : φ ≠ 0)
    (hmin : ∀ x ∈ A, ∀ B, MeasurableSet B →
      φ B ≤ Measure.infinitePi (fun _ : ℕ ↦ ν) {u | trajectory f x u (m * p) ∈ B})
    {F : X → ℝ} (hF : Measurable F) (hFi : Integrable F π) :
    ∀ᵐ z ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ ν),
      Tendsto (fun M : ℕ ↦ (∑ j ∈ Icc 1 M, F (trajectory f z.1 z.2 j)) / M) atTop
        (𝓝 (∫ x, F x ∂π)) := by
  set μ := π.prod (Measure.infinitePi fun _ : ℕ ↦ ν) with hμ
  -- The function cut off at the height `K`, and the rest.
  set B : ℕ → Set X := fun K ↦ {x | |F x| ≤ K} with hB
  have hFa : Measurable fun x ↦ |F x| := continuous_abs.measurable.comp hF
  have hBm : ∀ K, MeasurableSet (B K) := fun K ↦ measurableSet_le hFa measurable_const
  set R : ℕ → X → ℝ := fun K ↦ (B K)ᶜ.indicator fun x ↦ |F x| with hR
  have hRm : ∀ K, Measurable (R K) := fun K ↦ hFa.indicator (hBm K).compl
  have hR₀ : ∀ K x, 0 ≤ R K x := fun K ↦ Set.indicator_nonneg fun _ _ ↦ abs_nonneg _
  have hRi : ∀ K, Integrable (R K) π := fun K ↦ hFi.abs.indicator (hBm K).compl
  have hRlim : Tendsto (fun K ↦ ∫ x, R K x ∂π) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := π)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |F x|)
      (fun K ↦ (hRm K).aestronglyMeasurable) hFi.abs (fun K ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (hR₀ K x)]
      exact Set.indicator_le_self' (fun _ _ ↦ abs_nonneg _) x
    · obtain ⟨K₀, hK₀⟩ := exists_nat_ge |F x|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop K₀] with K hK
      have : x ∈ B K := hK₀.trans (by exact_mod_cast hK)
      simp [hR, this]
  have hsplit : ∀ K x, F x = (B K).indicator F x + (B K)ᶜ.indicator F x := fun K x ↦
    (congrFun (Set.indicator_self_add_compl (B K) F) x).symm
  have hRabs : ∀ K x, |(B K)ᶜ.indicator F x| = R K x := fun K x ↦ by
    by_cases hx : x ∈ B K <;> simp [hR, hx]
  -- The averages of the bounded part converge.
  have hbdd : ∀ K, ∀ᵐ z ∂μ, Tendsto (fun M : ℕ ↦
      (∑ j ∈ Icc 1 M, (B K).indicator F (trajectory f z.1 z.2 j)) / M) atTop
        (𝓝 (∫ x, (B K).indicator F x ∂π)) := fun K ↦ by
    have hms : MeasurableSet {z : X × (ℕ → U) | Tendsto (fun M : ℕ ↦
        (∑ j ∈ Icc 1 M, (B K).indicator F (trajectory f z.1 z.2 j)) / M) atTop
          (𝓝 (∫ x, (B K).indicator F x ∂π))} :=
      measurableSet_tendsto _ fun M ↦ (Finset.measurable_fun_sum _ fun j _ ↦
        (hF.indicator (hBm K)).comp (measurable_trajectory hf j)).div_const _
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hms).2 ?_
    have hπA' : ∀ᵐ x ∂π, x ∈ A := hπA
    filter_upwards [hπA'] with x hx
    refine ae_tendsto_average hf hp hper hA hπA hinv hπ hm hφ hmin (hF.indicator (hBm K))
      ⟨K, fun y ↦ ?_⟩ hx
    by_cases hy : y ∈ B K
    · rw [Set.indicator_of_mem hy]
      exact hy
    · simp [hy]
  -- For each `ε` the averages are eventually at a distance of at most `ε` from the integral.
  have key : ∀ ε > 0, ∀ᵐ z ∂μ, ∀ᶠ M : ℕ in atTop,
      |(∑ j ∈ Icc 1 M, F (trajectory f z.1 z.2 j)) / M - ∫ x, F x ∂π| ≤ ε := fun ε hε ↦ by
    have hlim : Tendsto (fun K ↦ ENNReal.ofReal ((p * ∫ x, R K x ∂π) / (ε / 3))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((hRlim.const_mul (p : ℝ)).div_const (ε / 3))
      simpa using this
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    filter_upwards [hRlim.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity)] with K hK
    refine le_trans ?_ (measure_exists_lt_average_le hf hp hper hπ (hRm K) (hR₀ K) (hRi K)
      (show (0 : ℝ) < ε / 3 by positivity))
    refine measure_mono_ae ?_
    filter_upwards [hbdd K] with z hz hbad
    by_contra hmax
    simp only [not_exists, not_lt] at hmax
    refine hbad ?_
    have h₁ : |∫ x, F x ∂π - ∫ x, (B K).indicator F x ∂π| ≤ ∫ x, R K x ∂π := by
      rw [← integral_sub hFi (hFi.indicator (hBm K))]
      refine (abs_integral_le_integral_abs).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
      simp only
      rw [hsplit K x, add_sub_cancel_left, hRabs]
    filter_upwards [(tendsto_iff_dist_tendsto_zero.1 hz).eventually_lt_const
      (show (0 : ℝ) < ε / 3 by positivity)] with M hM
    rw [Real.dist_eq] at hM
    have h₂ : |(∑ j ∈ Icc 1 M, F (trajectory f z.1 z.2 j)) / M -
        (∑ j ∈ Icc 1 M, (B K).indicator F (trajectory f z.1 z.2 j)) / M| ≤ ε / 3 := by
      refine le_trans ?_ (hmax M)
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast]
      gcongr
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [← hRabs]
      congr 1
      rw [sub_eq_iff_eq_add']
      exact hsplit K _
    rw [abs_le] at h₁ h₂ ⊢
    rw [abs_lt] at hM
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, hM.1, hM.2]
  have hall : ∀ᵐ z ∂μ, ∀ q : ℕ, ∀ᶠ M : ℕ in atTop,
      |(∑ j ∈ Icc 1 M, F (trajectory f z.1 z.2 j)) / M - ∫ x, F x ∂π| ≤ 1 / ((q : ℝ) + 1) :=
    ae_all_iff.2 fun q ↦ key _ (by positivity)
  filter_upwards [hall] with z hz
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
  filter_upwards [hz q] with M hM
  rw [Real.dist_eq]
  exact hM.trans_lt hq

/-- **The law of large numbers** for iterated random maps under Doeblin's condition, for a function
that is integrable for the stationary law: the time average tends to the average for the stationary
law with probability one, whatever the point of `A` was at first. -/
theorem ae_tendsto_average_of_integrable
    (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) (hp : 0 < p)
    (hper : ∀ n, f (n + p) = f n) (hA : MeasurableSet A) (hπA : π Aᶜ = 0)
    (hinv : ∀ n, ∀ x ∈ A, ∀ u, f n x u ∈ A)
    (hπ : ∀ n B, MeasurableSet B → ∫⁻ x, ν {u | f n x u ∈ B} ∂π = π B) (hm : 0 < m) (hφ : φ ≠ 0)
    (hmin : ∀ x ∈ A, ∀ B, MeasurableSet B →
      φ B ≤ Measure.infinitePi (fun _ : ℕ ↦ ν) {u | trajectory f x u (m * p) ∈ B})
    {F : X → ℝ} (hF : Measurable F) (hFi : Integrable F π) {x : X} (hx : x ∈ A) :
    ∀ᵐ u ∂Measure.infinitePi fun _ : ℕ ↦ ν,
      Tendsto (fun M : ℕ ↦ (∑ j ∈ Icc 1 M, F (trajectory f x u j)) / M) atTop
        (𝓝 (∫ x, F x ∂π)) := by
  set P := Measure.infinitePi fun _ : ℕ ↦ ν with hP
  -- The starting points and random numbers for which the averages converge.
  set C : Set (X × (ℕ → U)) := {z | Tendsto (fun M : ℕ ↦
    (∑ j ∈ Icc 1 M, F (trajectory f z.1 z.2 j)) / M) atTop (𝓝 (∫ x, F x ∂π))} with hC
  have hCm : MeasurableSet C := measurableSet_tendsto _ fun M ↦
    (Finset.measurable_fun_sum _ fun j _ ↦ hF.comp (measurable_trajectory hf j)).div_const _
  -- The points from which they do not converge almost surely are a null set.
  set B : Set X := {y | P (Prod.mk y ⁻¹' Cᶜ) = 0}ᶜ with hB
  have hBm : MeasurableSet B :=
    (measurable_measure_prodMk_left hCm.compl (measurableSet_singleton 0)).compl
  have hB₀ : π B = 0 := by
    have h := Measure.ae_ae_of_ae_prod
      (ae_prod_tendsto_average hf hp hper hA hπA hinv hπ hm hφ hmin hF hFi)
    exact h
  -- After each number of periods the point is in `B` or the averages converge.
  have hn : ∀ n : ℕ, ∀ᵐ u ∂P, trajectory f x u (n * p) ∈ B ∨
      (trajectory f x u (n * p), fun j ↦ u (n * p + j)) ∈ C := fun n ↦ by
    have hm₁ : Measurable fun u : ℕ → U ↦ trajectory f x u (n * p) :=
      (measurable_trajectory hf (n * p)).comp measurable_prodMk_left
    have hm₂ : Measurable fun u : ℕ → U ↦
        (trajectory f x u (n * p), fun j ↦ u (n * p + j)) :=
      hm₁.prodMk (.of_eval fun j ↦ measurable_pi_apply _)
    have hms : MeasurableSet {u : ℕ → U | trajectory f x u (n * p) ∈ B ∨
        (trajectory f x u (n * p), fun j ↦ u (n * p + j)) ∈ C} := (hm₁ hBm).union (hm₂ hCm)
    have hglue := measurePreserving_glue ν (n * p)
    rw [hP, ← hglue.map_eq, ae_map_iff hglue.aemeasurable hms]
    refine (Measure.ae_prod_mem_iff_ae_ae_mem (hglue.measurable hms)).2 (.of_forall fun v ↦ ?_)
    by_cases hv : trajectory f x v (n * p) ∈ B
    · refine .of_forall fun w ↦ .inl ?_
      rw [trajectory_glue_of_le f x _ _ le_rfl]
      exact hv
    · have hv' : ∀ᵐ w ∂P, (trajectory f x v (n * p), w) ∈ C := not_not.1 hv
      filter_upwards [hv'] with w hw
      refine .inr ?_
      rw [trajectory_glue_of_le f x _ _ le_rfl]
      convert hw using 2
      simp [glue]
  -- The probability that the point is in the null set `B` tends to zero.
  have hlim : Tendsto (fun n ↦ P {u | trajectory f x u (n * p) ∈ B}) atTop (𝓝 0) := by
    obtain ⟨C, r, hr, h⟩ := exists_geometric_bound hf hp hper hA hπA hinv hπ hm hφ hmin
    have hr' := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul C
    rw [mul_zero] at hr'
    have h₁ : Tendsto (fun n ↦ P.real {u | trajectory f x u n ∈ B}) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) hr'
      have := h x hx n B hBm
      rwa [measureReal_def (μ := π), hB₀, ENNReal.toReal_zero, sub_zero] at this
    exact ((ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) ENNReal.zero_ne_top).1
      h₁).comp (tendsto_id.atTop_mul_const' hp)
  have hleave : ∀ᵐ u ∂P, ¬ ∀ n, trajectory f x u (n * p) ∈ B := by
    have h₀ : P {u | ∀ n, trajectory f x u (n * p) ∈ B} = 0 :=
      le_antisymm (ge_of_tendsto' hlim fun n ↦
        measure_mono (Set.ofPred_subset_ofPred.2 fun u hu ↦ hu n)) zero_le
    exact measure_eq_zero_iff_ae_notMem.1 h₀
  filter_upwards [ae_all_iff.2 hn, hleave] with u hu hu'
  obtain ⟨n, hn'⟩ := not_forall.1 hu'
  have h : (trajectory f x u (n * p), fun j ↦ u (n * p + j)) ∈ C := (hu n).resolve_left hn'
  refine tendsto_average_of_add (n * p) (Tendsto.congr (fun M ↦ ?_) h)
  simp only [trajectory_add f x u (n * p), periodic_mul hper]

end RandomMaps
