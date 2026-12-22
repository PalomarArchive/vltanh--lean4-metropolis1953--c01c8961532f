module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.ProductMeasure

/-! # Iterated random maps

A point moves under a sequence of maps `f n`, periodic in `n`, that take independent random numbers
with the same law `ν`. If the probability of reaching a set after a number of periods has a lower
bound that does not depend on the point at first (Doeblin's condition), the law of the point after
`n` steps tends to the stationary law at a geometric rate, and time averages tend to the averages of
the stationary law. -/

@[expose] public section

namespace RandomMaps

open MeasureTheory Finset Filter Topology

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- The point after `n` steps from `x₀`, with the random numbers `u`. -/
def trajectory (f : ℕ → X → U → X) (x₀ : X) (u : ℕ → U) : ℕ → X
  | 0 => x₀
  | n + 1 => f n (trajectory f x₀ u n) (u n)

variable {f : ℕ → X → U → X} {p m : ℕ} {ν : Measure U} [IsProbabilityMeasure ν] {π : Measure X}
  [IsProbabilityMeasure π] {A : Set X} {φ : Measure X}

/-- The point after `n` steps is a measurable function of the starting point and the random
numbers. -/
theorem measurable_trajectory (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) (n : ℕ) :
    Measurable fun z : X × (ℕ → U) ↦ trajectory f z.1 z.2 n := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    exact (hf n).comp (ih.prodMk ((measurable_pi_apply n).comp measurable_snd))

/-- The sequence with the first `k` terms of `v`, followed by the terms of `w`. -/
def glue (k : ℕ) (z : (ℕ → U) × (ℕ → U)) (n : ℕ) : U := if n < k then z.1 n else z.2 (n - k)

/-- The combined sequence is a measurable function of the two sequences. -/
theorem measurable_glue (k : ℕ) : Measurable (glue (U := U) k) := by
  refine Measurable.of_eval fun n ↦ ?_
  by_cases h : n < k
  · simp only [glue, h, ite_true]
    exact (measurable_pi_apply n).comp measurable_fst
  · simp only [glue, h, ite_false]
    exact (measurable_pi_apply (n - k)).comp measurable_snd

/-- Independent random numbers remain so when the terms after the first `k` are replaced by those of
an independent sequence. -/
theorem measurePreserving_glue (ν : Measure U) [IsProbabilityMeasure ν] (k : ℕ) :
    MeasurePreserving (glue k)
      ((Measure.infinitePi fun _ : ℕ ↦ ν).prod (Measure.infinitePi fun _ ↦ ν))
      (Measure.infinitePi fun _ ↦ ν) := by
  classical
  refine ⟨measurable_glue k, Measure.eq_infinitePi _ fun s t ht ↦ ?_⟩
  have h : glue k ⁻¹' (Set.pi s t) = (Set.pi ({n ∈ s | n < k} : Finset ℕ) t) ×ˢ
      (Set.pi ({n ∈ s | ¬ n < k}.image (· - k) : Finset ℕ) fun n ↦ t (n + k)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter,
      Finset.mem_image, glue]
    constructor
    · refine fun h ↦ ⟨fun n hn ↦ by simpa [hn.2] using h n hn.1, ?_⟩
      rintro _ ⟨n, hn, rfl⟩
      simpa [hn.2, Nat.sub_add_cancel (not_lt.1 hn.2)] using h n hn.1
    · rintro ⟨h₁, h₂⟩ n hn
      by_cases hk : n < k
      · simpa [hk] using h₁ n ⟨hn, hk⟩
      · simpa [hk, Nat.sub_add_cancel (not_lt.1 hk)] using h₂ (n - k) ⟨n, ⟨hn, hk⟩, rfl⟩
  rw [Measure.map_apply (measurable_glue k) (.pi s.countable_toSet fun n _ ↦ ht n), h,
    Measure.prod_prod, Measure.infinitePi_pi _ fun n _ ↦ ht n,
    Measure.infinitePi_pi _ fun n _ ↦ ht (n + k), Finset.prod_image,
    ← Finset.prod_filter_mul_prod_filter_not s (· < k)]
  · congr 1
    refine Finset.prod_congr rfl fun n hn ↦ ?_
    rw [Nat.sub_add_cancel (not_lt.1 (Finset.mem_filter.1 hn).2)]
  · intro a ha b hb hab
    have := (Finset.mem_filter.1 ha).2
    have := (Finset.mem_filter.1 hb).2
    dsimp only at hab
    omega

omit [MeasurableSpace X] [MeasurableSpace U] in
/-- The first `k` steps depend only on the first `k` random numbers. -/
theorem trajectory_glue_of_le (f : ℕ → X → U → X) (x : X) (k : ℕ) (z : (ℕ → U) × (ℕ → U)) {n : ℕ}
    (hn : n ≤ k) : trajectory f x (glue k z) n = trajectory f x z.1 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [trajectory, ih (by omega), glue, show n < k by omega, ite_true]

omit [MeasurableSpace X] [MeasurableSpace U] in
/-- The steps after the first `k` start from the point reached, with the random numbers that
follow. -/
theorem trajectory_glue_add (f : ℕ → X → U → X) (x : X) (k n : ℕ) (z : (ℕ → U) × (ℕ → U)) :
    trajectory f x (glue k z) (k + n) =
      trajectory (fun j ↦ f (k + j)) (trajectory f x z.1 k) z.2 n := by
  induction n with
  | zero => exact trajectory_glue_of_le f x k z le_rfl
  | succ n ih =>
    rw [← add_assoc, trajectory, ih, trajectory]
    simp [glue]

omit [MeasurableSpace X] [MeasurableSpace U] in
/-- An invariant set contains the points after all steps. -/
theorem trajectory_mem (hinv : ∀ n, ∀ x ∈ A, ∀ u, f n x u ∈ A) {x : X} (hx : x ∈ A) (u : ℕ → U)
    (n : ℕ) : trajectory f x u n ∈ A := by
  induction n with
  | zero => exact hx
  | succ n ih => exact hinv n _ ih _

/-- The mean of `G` at the point after `n` steps from `x`. -/
private noncomputable def mean (ν : Measure U) (f : ℕ → X → U → X) (n : ℕ) (G : X → ℝ) (x : X) :
    ℝ :=
  ∫ u, G (trajectory f x u n) ∂Measure.infinitePi fun _ : ℕ ↦ ν

private theorem integrable_bounded {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {G : Z → ℝ} (hG : Measurable G) {K : ℝ} (hK : ∀ x, |G x| ≤ K) :
    Integrable G μ :=
  .of_bound hG.aestronglyMeasurable K (.of_forall hK)

private theorem measurable_mean (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) (n : ℕ)
    {G : X → ℝ} (hG : Measurable G) : Measurable (mean ν f n G) :=
  (StronglyMeasurable.integral_prod_right'
    (hG.comp (measurable_trajectory hf n)).stronglyMeasurable).measurable

private theorem abs_integral_le {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {G : Z → ℝ} {K : ℝ} (hK : ∀ x, |G x| ≤ K) : |∫ x, G x ∂μ| ≤ K := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := G) (.of_forall hK)

omit [MeasurableSpace X] in
private theorem abs_mean_le (n : ℕ) {G : X → ℝ} {K : ℝ} (hK : ∀ x, |G x| ≤ K) (x : X) :
    |mean ν f n G x| ≤ K := abs_integral_le fun _ ↦ hK _

private theorem integral_glue {H : (ℕ → U) → ℝ} (hH : Measurable H) {K : ℝ} (hK : ∀ u, |H u| ≤ K)
    (k : ℕ) : ∫ u, H u ∂Measure.infinitePi (fun _ : ℕ ↦ ν) =
      ∫ v, ∫ w, H (glue k (v, w)) ∂Measure.infinitePi (fun _ : ℕ ↦ ν)
        ∂Measure.infinitePi fun _ : ℕ ↦ ν := by
  rw [← (measurePreserving_glue ν k).map_eq, integral_map (measurable_glue k).aemeasurable
    hH.aestronglyMeasurable, (measurePreserving_glue ν k).map_eq,
    integral_prod _ (integrable_bounded (G := fun z ↦ H (glue k z)) (hH.comp (measurable_glue k))
      fun _ ↦ hK _)]

private theorem mean_add (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) (k n : ℕ) {G : X → ℝ}
    (hG : Measurable G) {K : ℝ} (hK : ∀ x, |G x| ≤ K) (x : X) :
    mean ν f (k + n) G x = mean ν f k (mean ν (fun j ↦ f (k + j)) n G) x := by
  rw [mean, integral_glue (H := fun u ↦ G (trajectory f x u (k + n)))
    (hG.comp ((measurable_trajectory hf (k + n)).comp measurable_prodMk_left)) (fun _ ↦ hK _) k]
  simp only [trajectory_glue_add]
  rfl

private theorem integral_mean (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2)
    (hπ : ∀ n B, MeasurableSet B → ∫⁻ x, ν {u | f n x u ∈ B} ∂π = π B) (n : ℕ) {G : X → ℝ}
    (hG : Measurable G) {K : ℝ} (hK : ∀ x, |G x| ≤ K) :
    ∫ x, mean ν f n G x ∂π = ∫ x, G x ∂π := by
  induction n generalizing G with
  | zero => simp [mean, trajectory]
  | succ n ih =>
    have hm : Measurable fun z : X × (ℕ → U) ↦ f n z.1 (z.2 0) :=
      (hf n).comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
    have hmap : (π.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map (fun z ↦ f n z.1 (z.2 0)) = π := by
      ext B hB
      rw [Measure.map_apply hm hB, Measure.prod_apply (hm hB), ← hπ n B hB]
      refine lintegral_congr fun x ↦ ?_
      have hB' : MeasurableSet {u | f n x u ∈ B} := (hf n).comp measurable_prodMk_left hB
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0).measure_preimage
        hB'.nullMeasurableSet
    have hg : ∀ x, mean ν f (n + 1) G x = mean ν f n (mean ν (fun j ↦ f (n + j)) 1 G) x :=
      mean_add hf n 1 hG hK
    simp only [hg]
    rw [ih (measurable_mean (fun j ↦ hf (n + j)) 1 hG) (abs_mean_le 1 hK)]
    conv_rhs => rw [← hmap, integral_map hm.aemeasurable hG.aestronglyMeasurable,
      integral_prod _ (integrable_bounded (G := fun z : X × (ℕ → U) ↦ G (f n z.1 (z.2 0)))
        (hG.comp hm) fun _ ↦ hK _)]
    rfl

private theorem integral_mem_Icc {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ}
    (hg : Measurable g) {K : ℝ} (hK : ∀ x, |g x| ≤ K) {a b : ℝ} (h : ∀ᵐ x ∂μ, g x ∈ Set.Icc a b) :
    ∫ x, g x ∂μ ∈ Set.Icc a b :=
  (convex_Icc a b).integral_mem isClosed_Icc h (integrable_bounded hg hK)

/-- The oscillation over `A` of the mean after `q` times `m` periods, and `n` more steps, is at most
`(1 - φ X) ^ q` times `2 K`, for a function with values between `-K` and `K`. -/
private theorem mean_mem_Icc (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2)
    (hper : ∀ n, f (n + p) = f n) (hA : MeasurableSet A) (hinv : ∀ n, ∀ x ∈ A, ∀ u, f n x u ∈ A)
    [IsFiniteMeasure φ] (hmin : ∀ x ∈ A, ∀ B, MeasurableSet B →
      φ B ≤ Measure.infinitePi (fun _ : ℕ ↦ ν) {u | trajectory f x u (m * p) ∈ B})
    {G : X → ℝ} (hG : Measurable G) {K : ℝ} (hK : ∀ x, |G x| ≤ K) (q n : ℕ) :
    ∃ a, ∀ z ∈ A, mean ν f (q * (m * p) + n) G z ∈
      Set.Icc a (a + (1 - φ.real Set.univ) ^ q * (2 * K)) := by
  induction q with
  | zero =>
    refine ⟨-K, fun z _ ↦ ?_⟩
    have := abs_le.1 (abs_mean_le (ν := ν) (f := f) (0 * (m * p) + n) hK z)
    constructor <;> linarith
  | succ q ih =>
    obtain ⟨a, ha⟩ := ih
    set g := mean ν f (q * (m * p) + n) G with hg
    have hgm : Measurable g := measurable_mean hf _ hG
    have hgK : ∀ x, |g x| ≤ K := abs_mean_le _ hK
    set d := (1 - φ.real Set.univ) ^ q * (2 * K) with hd
    refine ⟨∫ x, g x ∂φ + (1 - φ.real Set.univ) * a, fun z hz ↦ ?_⟩
    have hshift : (fun j ↦ f (m * p + j)) = f := by
      have h : ∀ m j, f (m * p + j) = f j := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => intro j; rw [← ih j, ← hper (m * p + j)]; congr 1; ring
      exact funext (h m)
    have htm : Measurable fun u : ℕ → U ↦ trajectory f z u (m * p) :=
      (measurable_trajectory hf (m * p)).comp measurable_prodMk_left
    set Q := (Measure.infinitePi fun _ : ℕ ↦ ν).map fun u ↦ trajectory f z u (m * p) with hQ
    have : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff htm.aemeasurable).2 inferInstance
    have hle : φ ≤ Q := Measure.le_iff.2 fun B hB ↦ by
      rw [hQ, Measure.map_apply htm hB]; exact hmin z hz B hB
    have hQA : ∀ᵐ x ∂Q, x ∈ A := by
      refine (ae_map_iff htm.aemeasurable hA).2 ?_
      exact .of_forall fun u ↦ trajectory_mem hinv hz u _
    have hmean : mean ν f ((q + 1) * (m * p) + n) G z = ∫ x, g x ∂(Q - φ) + ∫ x, g x ∂φ := by
      rw [show (q + 1) * (m * p) + n = m * p + (q * (m * p) + n) by ring, mean_add hf _ _ hG hK,
        hshift, ← integral_add_measure (integrable_bounded hgm hgK) (integrable_bounded hgm hgK),
        Measure.sub_add_cancel_of_le hle, hQ,
        integral_map htm.aemeasurable hgm.aestronglyMeasurable, mean]
    have hmass : (Q - φ).real Set.univ = 1 - φ.real Set.univ := by
      rw [measureReal_def, Measure.sub_apply .univ hle, ENNReal.toReal_sub_of_le (hle _)
        (measure_ne_top _ _)]
      simp [measureReal_def]
    have hae : ∀ᵐ x ∂(Q - φ), g x ∈ Set.Icc a (a + d) :=
      Filter.Eventually.mono (ae_mono Measure.sub_le hQA) ha
    have h₁ := integral_mono_ae (integrable_const a) (integrable_bounded hgm hgK)
      (hae.mono fun x hx ↦ hx.1)
    have h₂ := integral_mono_ae (integrable_bounded hgm hgK) (integrable_const (a + d))
      (hae.mono fun x hx ↦ hx.2)
    rw [integral_const, hmass, smul_eq_mul] at h₁ h₂
    rw [hmean, pow_succ', mul_assoc, ← hd]
    constructor <;> linarith

/-- The mean of a bounded function tends to its mean for the stationary law at a geometric rate,
from every point of `A` and from every time `s` on. -/
private theorem exists_mean_bound (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) (hp : 0 < p)
    (hper : ∀ n, f (n + p) = f n) (hA : MeasurableSet A) (hπA : π Aᶜ = 0)
    (hinv : ∀ n, ∀ x ∈ A, ∀ u, f n x u ∈ A)
    (hπ : ∀ n B, MeasurableSet B → ∫⁻ x, ν {u | f n x u ∈ B} ∂π = π B) (hm : 0 < m) (hφ : φ ≠ 0)
    (hmin : ∀ x ∈ A, ∀ B, MeasurableSet B →
      φ B ≤ Measure.infinitePi (fun _ : ℕ ↦ ν) {u | trajectory f x u (m * p) ∈ B}) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ (G : X → ℝ) (K : ℝ), Measurable G → (∀ x, |G x| ≤ K) → ∀ x ∈ A,
      ∀ s n, |mean ν (fun j ↦ f (s + j)) n G x - ∫ x, G x ∂π| ≤ 8 * K * r ^ n := by
  have hπA' : ∀ᵐ x ∂π, x ∈ A := hπA
  obtain ⟨x₀, hx₀⟩ := hπA'.exists
  have hφ₁ : φ Set.univ ≤ 1 := (hmin x₀ hx₀ _ .univ).trans prob_le_one
  have : IsFiniteMeasure φ := ⟨hφ₁.trans_lt ENNReal.one_lt_top⟩
  have hc₁ : φ.real Set.univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hφ₁)
  have hc₀ : 0 < φ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hφ) (measure_ne_top _ _)
  set ρ := max (1 / 2) (1 - φ.real Set.univ) with hρ
  have hρ₀ : 1 / 2 ≤ ρ := le_max_left _ _
  have hρ₁ : ρ < 1 := max_lt (by norm_num) (by linarith)
  have hmp : 0 < m * p := Nat.mul_pos hm hp
  set r := ρ ^ (((m * p : ℕ) : ℝ)⁻¹) with hr
  have hr₀ : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hr₁ : r < 1 := Real.rpow_lt_one (by linarith) hρ₁ (by positivity)
  have hrpow : r ^ (m * p) = ρ := Real.rpow_inv_natCast_pow (by linarith) hmp.ne'
  refine ⟨r, ⟨hr₀, hr₁⟩, fun G K hG hK x hx s n ↦ ?_⟩
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK x)
  have hf' : ∀ s n, Measurable fun z : X × U ↦ f (s + n) z.1 z.2 := fun s n ↦ hf _
  -- It is enough to find an interval that contains both means.
  suffices h : ∃ a, ∃ q : ℕ, n ≤ (q + 2) * (m * p) ∧
      mean ν (fun j ↦ f (s + j)) n G x ∈ Set.Icc a (a + (1 - φ.real Set.univ) ^ q * (2 * K)) ∧
      ∫ x, G x ∂π ∈ Set.Icc a (a + (1 - φ.real Set.univ) ^ q * (2 * K)) by
    obtain ⟨a, q, hq, h₁, h₂⟩ := h
    have h₃ : (1 - φ.real Set.univ) ^ q ≤ 4 * r ^ n := calc
      (1 - φ.real Set.univ) ^ q ≤ ρ ^ q := pow_le_pow_left₀ (by linarith) (le_max_right _ _) q
      _ ≤ ρ ^ q * (4 * ρ ^ 2) := le_mul_of_one_le_right (by positivity) (by nlinarith)
      _ = 4 * r ^ ((q + 2) * (m * p)) := by rw [mul_comm (q + 2), pow_mul, hrpow]; ring
      _ ≤ 4 * r ^ n := by gcongr 4 * ?_; exact pow_le_pow_of_le_one hr₀.le hr₁.le hq
    calc _ ≤ (1 - φ.real Set.univ) ^ q * (2 * K) := by
          rw [abs_le]; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
      _ ≤ 4 * r ^ n * (2 * K) := by gcongr
      _ = _ := by ring
  obtain ⟨k, hk, hsk⟩ : ∃ k < p, p ∣ s + k := by
    have h := Nat.div_add_mod s p
    have h' := Nat.mod_lt s hp
    rcases (s % p).eq_zero_or_pos with h₀ | h₀
    · exact ⟨0, hp, by simpa using Nat.dvd_of_mod_eq_zero h₀⟩
    · exact ⟨p - s % p, by omega, s / p + 1, by rw [mul_add]; omega⟩
  have hpm : p ≤ m * p := Nat.le_mul_of_pos_left p hm
  rcases lt_or_ge n k with hnk | hnk
  · refine ⟨-K, 0, by nlinarith, ?_, ?_⟩
    · have := abs_le.1 (abs_mean_le (ν := ν) (f := fun j ↦ f (s + j)) n hK x)
      constructor <;> linarith
    · have := abs_le.1 (abs_integral_le (μ := π) hK)
      constructor <;> linarith
  · obtain ⟨n₁, rfl⟩ := Nat.exists_eq_add_of_le hnk
    obtain ⟨a, ha⟩ := mean_mem_Icc hf hper hA hinv hmin hG hK (n₁ / (m * p)) (n₁ % (m * p))
    rw [Nat.div_add_mod' n₁ (m * p)] at ha
    refine ⟨a, n₁ / (m * p), ?_, ?_, ?_⟩
    · have := Nat.lt_div_mul_add (a := n₁) hmp
      nlinarith
    · have hshift : (fun j ↦ f (s + (k + j))) = f := by
        obtain ⟨l, hl⟩ := hsk
        have h : ∀ l j, f (p * l + j) = f j := by
          intro l
          induction l with
          | zero => simp
          | succ l ih => intro j; rw [← ih j, ← hper (p * l + j)]; congr 1; ring
        funext j
        rw [← add_assoc, hl, h]
      rw [mean_add (hf' s) _ _ hG hK, hshift]
      have htm : Measurable fun u : ℕ → U ↦ trajectory (fun j ↦ f (s + j)) x u k :=
        (measurable_trajectory (hf' s) k).comp measurable_prodMk_left
      exact integral_mem_Icc (g := fun u : ℕ → U ↦ mean ν f n₁ G
        (trajectory (fun j ↦ f (s + j)) x u k)) ((measurable_mean hf n₁ hG).comp htm)
        (fun _ ↦ abs_mean_le _ hK _)
        (.of_forall fun u ↦ ha _ (trajectory_mem (fun n ↦ hinv (s + n)) hx u k))
    · rw [← integral_mean hf hπ n₁ hG hK]
      exact integral_mem_Icc (measurable_mean hf n₁ hG) (abs_mean_le _ hK) (hπA'.mono ha)

/-- If averages of terms bounded by `K` tend to zero along the squares, they tend to zero. -/
private theorem tendsto_average_of_sq {s : ℕ → ℝ} {K : ℝ} (hs : ∀ a b, |s (a + b) - s a| ≤ K * b)
    (h : Tendsto (fun k : ℕ ↦ s (k ^ 2) / (k ^ 2 : ℕ)) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ ↦ s M / M) atTop (𝓝 0) := by
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (hs 0 1)
  have hsqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b ^ 2, fun a ha ↦ Nat.le_sqrt'.2 ha⟩
  have h₁ : Tendsto (fun M : ℕ ↦ |s (M.sqrt ^ 2) / (M.sqrt ^ 2 : ℕ)| + 2 * K / M.sqrt) atTop
      (𝓝 0) := by
    have := (h.abs.add (tendsto_const_div_atTop_nhds_zero_nat (2 * K))).comp hsqrt
    rwa [abs_zero, add_zero] at this
  refine squeeze_zero_norm' ?_ h₁
  filter_upwards [eventually_ge_atTop 1] with M hM
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (Nat.sqrt_le' M)
  have hb' : b ≤ 2 * M.sqrt := by have := Nat.sqrt_le_add M; nlinarith
  have hk : (0 : ℝ) < M.sqrt := by exact_mod_cast Nat.sqrt_pos.2 hM
  have hb'' : (b : ℝ) ≤ 2 * M.sqrt := by exact_mod_cast hb'
  have h₂ := hs (M.sqrt ^ 2) b
  rw [← hb] at h₂
  have hM' : ((M.sqrt : ℝ)) ^ 2 ≤ M := by exact_mod_cast Nat.sqrt_le' M
  have h₃ : |s M| ≤ |s (M.sqrt ^ 2)| + K * (2 * M.sqrt) := by
    have := abs_sub_abs_le_abs_sub (s M) (s (M.sqrt ^ 2))
    have := mul_le_mul_of_nonneg_left hb'' hK
    linarith
  rw [Real.norm_eq_abs, abs_div, abs_div, Nat.abs_cast, Nat.abs_cast, Nat.cast_pow]
  calc |s M| / M ≤ (|s (M.sqrt ^ 2)| + K * (2 * M.sqrt)) / M := by gcongr
    _ ≤ (|s (M.sqrt ^ 2)| + K * (2 * M.sqrt)) / (M.sqrt : ℝ) ^ 2 := by gcongr
    _ = _ := by field_simp

/-- If the terms are bounded and the second moments of their sums grow at most linearly, the
averages tend to zero almost surely. -/
private theorem ae_tendsto_average_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {K : ℝ}
    (hK : ∀ i u, |Y i u| ≤ K) {c : ℝ}
    (hc : ∀ M : ℕ, ∫ u, (∑ i ∈ range M, Y i u) ^ 2 ∂P ≤ c * M) :
    ∀ᵐ u ∂P, Tendsto (fun M : ℕ ↦ (∑ i ∈ range M, Y i u) / M) atTop (𝓝 0) := by
  set S : ℕ → Ω → ℝ := fun M u ↦ ∑ i ∈ range M, Y i u with hS
  have hSm : ∀ M, Measurable (S M) := fun M ↦ Finset.measurable_sum _ fun i _ ↦ hY i
  have hSK : ∀ M u, |S M u| ≤ M * K := fun M u ↦ by
    simpa using (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul (range M) _ K fun i _ ↦ hK i u)
  set Z : ℕ → Ω → ℝ := fun k u ↦ (S (k ^ 2) u / (k ^ 2 : ℕ)) ^ 2 with hZ
  have hZm : ∀ k, Measurable (Z k) := fun k ↦ ((hSm _).div_const _).pow_const _
  have hZi : ∀ k, Integrable (Z k) P := fun k ↦ by
    refine integrable_bounded (hZm k) (K := ((k ^ 2 : ℕ) * K / (k ^ 2 : ℕ)) ^ 2) fun u ↦ ?_
    change |(S (k ^ 2) u / (k ^ 2 : ℕ)) ^ 2| ≤ _
    rw [abs_pow, abs_div, Nat.abs_cast]
    gcongr
    exact hSK _ _
  have hZc : ∀ k, ∫ u, Z k u ∂P ≤ c * (1 / (k : ℝ) ^ 2) := fun k ↦ by
    simp only [hZ, div_pow]
    rw [integral_div]
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · have : (0 : ℝ) < k := by exact_mod_cast hk
      calc _ ≤ c * (k ^ 2 : ℕ) / ((k ^ 2 : ℕ) : ℝ) ^ 2 := by gcongr; exact hc _
        _ = _ := by push_cast; field_simp
  have hfin : ∫⁻ u, ∑' k, ENNReal.ofReal (Z k u) ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun k ↦ (hZm k).ennreal_ofReal.aemeasurable]
    have hsum : Summable fun k : ℕ ↦ c * (1 / (k : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left c
    refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum fun k ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hZi k) (.of_forall fun u ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hZc k)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k ↦ (hZm k).ennreal_ofReal.aemeasurable) hfin]
    with u hu
  refine tendsto_average_of_sq (s := fun M ↦ S M u) (K := K) (fun a b ↦ ?_) ?_
  · simp only [hS]
    rw [Finset.sum_range_add, add_sub_cancel_left, mul_comm]
    simpa using (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul (range b) _ K fun i _ ↦ hK (a + i) u)
  · have h₁ := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hu.ne
    have h₂ : Tendsto (fun k ↦ Z k u) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁
      refine this.congr fun k ↦ ?_
      exact ENNReal.toReal_ofReal (sq_nonneg _)
    have h₃ := (Real.continuous_sqrt.tendsto 0).comp h₂
    rw [Real.sqrt_zero] at h₃
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 (h₃.congr fun k ↦ Real.sqrt_sq_eq_abs _)

/-- If the correlations of bounded terms decay geometrically with the distance, the second moments
of the sums grow at most linearly. -/
private theorem integral_sum_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {K : ℝ}
    (hK : ∀ i u, |Y i u| ≤ K) {c r : ℝ} (hc₀ : 0 ≤ c) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hc : ∀ i n : ℕ, |∫ u, Y i u * Y (i + n) u ∂P| ≤ c * r ^ n) (M : ℕ) :
    ∫ u, (∑ i ∈ range M, Y i u) ^ 2 ∂P ≤ (c * (2 * (1 - r)⁻¹ + 1)) * M := by
  have hint : ∀ i j, Integrable (fun u ↦ Y i u * Y j u) P := fun i j ↦
    integrable_bounded ((hY i).mul (hY j)) (K := K * K) fun u ↦ by
      rw [abs_mul]
      exact mul_le_mul (hK i u) (hK j u) (abs_nonneg _) ((abs_nonneg _).trans (hK i u))
  induction M with
  | zero => simp
  | succ M ih =>
    have h₁ : ∀ u, (∑ i ∈ range (M + 1), Y i u) ^ 2 =
        (∑ i ∈ range M, Y i u) ^ 2 + (2 * ∑ i ∈ range M, Y i u * Y M u + Y M u * Y M u) := by
      intro u
      rw [Finset.sum_range_succ, ← Finset.sum_mul]; ring
    have h₂ : Integrable (fun u ↦ (∑ i ∈ range M, Y i u) ^ 2) P := by
      simp only [sq, Finset.sum_mul_sum]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j
    have h₃ : Integrable (fun u ↦ ∑ i ∈ range M, Y i u * Y M u) P :=
      integrable_finsetSum _ fun i _ ↦ hint i M
    simp only [h₁]
    have h₃' : Integrable (fun u ↦ 2 * ∑ i ∈ range M, Y i u * Y M u + Y M u * Y M u) P :=
      (h₃.const_mul 2).add (hint M M)
    rw [integral_add h₂ h₃', integral_add (h₃.const_mul 2) (hint M M),
      integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i M]
    have h₄ : ∑ i ∈ range M, ∫ u, Y i u * Y M u ∂P ≤ c * (1 - r)⁻¹ := calc
      _ ≤ ∑ i ∈ range M, c * r ^ (M - i) := by
        refine Finset.sum_le_sum fun i hi ↦ (le_abs_self _).trans ?_
        have := hc i (M - i)
        rwa [Nat.add_sub_cancel' (Finset.mem_range.1 hi).le] at this
      _ ≤ ∑ i ∈ range (M + 1), c * r ^ (M - i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (by simp) fun _ _ _ ↦ by positivity
      _ = c * ∑ i ∈ range (M + 1), r ^ i := by
        rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun i ↦ c * r ^ i)]
        simp only [Nat.add_sub_cancel]
      _ ≤ c * (1 - r)⁻¹ := by
        rw [← tsum_geometric_of_lt_one hr₀ hr₁]
        gcongr
        exact (summable_geometric_of_lt_one hr₀ hr₁).sum_le_tsum _ fun _ _ ↦ by positivity
    have h₅ := (le_abs_self _).trans (hc M 0)
    simp only [add_zero, pow_zero, mul_one] at h₅
    push_cast
    linarith

/-- **Doeblin's theorem** for iterated random maps with the period `p`. The set `A` is invariant,
the law `π` is stationary for each map and has its mass on `A`, and after `m` periods the law of the
point is at least the nonzero measure `φ`, whatever the point of `A` was at first. -/
theorem exists_geometric_bound (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) (hp : 0 < p)
    (hper : ∀ n, f (n + p) = f n) (hA : MeasurableSet A) (hπA : π Aᶜ = 0)
    (hinv : ∀ n, ∀ x ∈ A, ∀ u, f n x u ∈ A)
    (hπ : ∀ n B, MeasurableSet B → ∫⁻ x, ν {u | f n x u ∈ B} ∂π = π B) (hm : 0 < m) (hφ : φ ≠ 0)
    (hmin : ∀ x ∈ A, ∀ B, MeasurableSet B →
      φ B ≤ Measure.infinitePi (fun _ : ℕ ↦ ν) {u | trajectory f x u (m * p) ∈ B}) :
    ∃ C, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ A, ∀ (n : ℕ) (B : Set X), MeasurableSet B →
      |(Measure.infinitePi fun _ : ℕ ↦ ν).real {u | trajectory f x u n ∈ B} - π.real B| ≤
        C * r ^ n := by
  obtain ⟨r, hr, h⟩ := exists_mean_bound hf hp hper hA hπA hinv hπ hm hφ hmin
  refine ⟨8 * 1, r, hr, fun x hx n B hB ↦ ?_⟩
  have h₁ := h (B.indicator 1) 1 (measurable_one.indicator hB)
    (fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]) x hx 0 n
  have h₂ : MeasurableSet {u : ℕ → U | trajectory f x u n ∈ B} :=
    (measurable_trajectory hf n).comp measurable_prodMk_left hB
  have h₃ : mean ν (fun j ↦ f (0 + j)) n (B.indicator 1) x =
      (Measure.infinitePi fun _ : ℕ ↦ ν).real {u | trajectory f x u n ∈ B} := by
    rw [← integral_indicator_one h₂]
    simp only [zero_add]
    rfl
  rwa [h₃, integral_indicator_one hB] at h₁

/-- **The law of large numbers** for iterated random maps under Doeblin's condition: the time
average of a bounded function tends to its average for the stationary law, with probability one. -/
theorem ae_tendsto_average (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) (hp : 0 < p)
    (hper : ∀ n, f (n + p) = f n) (hA : MeasurableSet A) (hπA : π Aᶜ = 0)
    (hinv : ∀ n, ∀ x ∈ A, ∀ u, f n x u ∈ A)
    (hπ : ∀ n B, MeasurableSet B → ∫⁻ x, ν {u | f n x u ∈ B} ∂π = π B) (hm : 0 < m) (hφ : φ ≠ 0)
    (hmin : ∀ x ∈ A, ∀ B, MeasurableSet B →
      φ B ≤ Measure.infinitePi (fun _ : ℕ ↦ ν) {u | trajectory f x u (m * p) ∈ B})
    {F : X → ℝ} (hF : Measurable F) (hb : ∃ K, ∀ x, |F x| ≤ K) {x : X} (hx : x ∈ A) :
    ∀ᵐ u ∂Measure.infinitePi fun _ : ℕ ↦ ν,
      Tendsto (fun M : ℕ ↦ (∑ j ∈ Icc 1 M, F (trajectory f x u j)) / M) atTop
        (𝓝 (∫ x, F x ∂π)) := by
  obtain ⟨r, hr, h⟩ := exists_mean_bound hf hp hper hA hπA hinv hπ hm hφ hmin
  obtain ⟨K, hK⟩ := hb
  set e := ∫ x, F x ∂π with he
  -- The deviation of `F` from its mean.
  have hG : Measurable fun x ↦ F x - e := hF.sub_const e
  have hGK : ∀ x, |F x - e| ≤ 2 * K := fun x ↦ by
    have := abs_sub (F x) e
    have := hK x
    have : |e| ≤ K := abs_integral_le hK
    linarith
  have hG₀ : ∫ x, (F x - e) ∂π = 0 := by
    rw [integral_sub (integrable_bounded hF hK) (integrable_const e)]
    simp [he]
  have hK₀ : 0 ≤ 2 * K := (abs_nonneg _).trans (hGK x)
  have ht : ∀ n, Measurable fun u : ℕ → U ↦ trajectory f x u n := fun n ↦
    (measurable_trajectory hf n).comp measurable_prodMk_left
  -- The correlations decay geometrically.
  have hcorr : ∀ i n : ℕ, |∫ u, (F (trajectory f x u (i + 1)) - e) *
      (F (trajectory f x u (i + n + 1)) - e) ∂Measure.infinitePi (fun _ : ℕ ↦ ν)| ≤
      2 * K * (8 * (2 * K)) * r ^ n := fun i n ↦ by
    have hle : ∀ a b, |(F a - e) * (F b - e)| ≤ 2 * K * (2 * K) := fun a b ↦ by
      rw [abs_mul]
      exact mul_le_mul (hGK a) (hGK b) (abs_nonneg _) hK₀
    rw [integral_glue (H := fun u ↦ (F (trajectory f x u (i + 1)) - e) *
      (F (trajectory f x u (i + n + 1)) - e)) ((hG.comp (ht _)).mul (hG.comp (ht _)))
      (fun _ ↦ hle _ _) (i + 1)]
    refine abs_integral_le fun v ↦ ?_
    simp only [show i + n + 1 = i + 1 + n by ring, trajectory_glue_add,
      trajectory_glue_of_le f x _ _ le_rfl]
    rw [integral_const_mul, abs_mul, mul_assoc (2 * K)]
    have h₁ := h _ _ hG hGK _ (trajectory_mem hinv hx v (i + 1)) (i + 1) n
    rw [hG₀, sub_zero] at h₁
    exact mul_le_mul (hGK _) h₁ (abs_nonneg _) hK₀
  have hlim := ae_tendsto_average_zero (P := Measure.infinitePi fun _ : ℕ ↦ ν)
    (Y := fun i u ↦ F (trajectory f x u (i + 1)) - e) (fun i ↦ hG.comp (ht _)) (fun _ _ ↦ hGK _)
    (integral_sum_sq_le (fun i ↦ hG.comp (ht _)) (fun _ _ ↦ hGK _) (by positivity) hr.1.le hr.2
      hcorr)
  filter_upwards [hlim] with u hu
  have hu' := hu.add_const e
  rw [zero_add] at hu'
  refine hu'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM' : (M : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hM', sub_add_cancel, Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun j ↦ F (trajectory f x u j)) 0 M 1]
  rfl

end RandomMaps
