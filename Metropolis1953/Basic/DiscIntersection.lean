module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # The common part of two discs

The area common to two unit discs of the plane, as a function of the distance `r` of the centres:
`2 arccos (r / 2) - (r / 2) √(4 - r ^ 2)` for `r ≤ 2`, and zero for `r ≥ 2`. Its moments
`∫ r * commonArea r ^ m` have closed forms after the substitution `r = 2 cos (s / 2)`. The plane is
`ℂ`, where the rotations are multiplications. -/

@[expose] public section

namespace DiscIntersection

open MeasureTheory Real Set

/-- The area common to two unit discs with centres at the distance `r`. For `r ≥ 2` both terms
vanish, because `arccos` is zero on `[1, ∞)` and the square root is zero on the negative numbers. -/
noncomputable def commonArea (r : ℝ) : ℝ := 2 * arccos (r / 2) - r / 2 * √(4 - r ^ 2)

/-- The common area is a continuous function of the distance of the centres. -/
theorem continuous_commonArea : Continuous commonArea := by
  unfold commonArea
  fun_prop

/-- Two unit discs with centres at a distance of at least two have no common area. -/
theorem commonArea_of_two_le {r : ℝ} (hr : 2 ≤ r) : commonArea r = 0 := by
  rw [commonArea, arccos_of_one_le (by linarith), sqrt_eq_zero_of_nonpos (by nlinarith)]
  simp

/-- With `r = 2 cos (s / 2)`, the common area is `s - sin s`: `s` is the angle under which the
common chord is seen from each centre. -/
theorem commonArea_two_mul_cos {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ 2 * π) :
    commonArea (2 * cos (s / 2)) = s - sin s := by
  have h : √(4 - (2 * cos (s / 2)) ^ 2) = 2 * sin (s / 2) := by
    rw [show 4 - (2 * cos (s / 2)) ^ 2 = (2 * sin (s / 2)) ^ 2 by
      linear_combination -4 * sin_sq_add_cos_sq (s / 2)]
    exact sqrt_sq (mul_nonneg zero_le_two
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
  rw [commonArea, h, mul_div_cancel_left₀ _ two_ne_zero, arccos_cos (by linarith) (by linarith)]
  conv_rhs => rw [show s = 2 * (s / 2) by ring, sin_two_mul]
  ring

/-- The integral of the horizontal width `2 √(1 - y²) - r` of the common part. -/
private theorem integral_width {r : ℝ} (hr : 0 ≤ r) :
    ∫ y in (-√(1 - (r / 2) ^ 2))..√(1 - (r / 2) ^ 2), (2 * √(1 - y ^ 2) - r) = commonArea r := by
  rcases le_total 2 r with h2 | h2
  · rw [sqrt_eq_zero_of_nonpos (by nlinarith), commonArea_of_two_le h2]
    simp
  set h := √(1 - (r / 2) ^ 2) with hh
  have h0 : 0 ≤ h := sqrt_nonneg _
  have hsq : h ^ 2 = 1 - (r / 2) ^ 2 := sq_sqrt (by nlinarith)
  have h1 : √(1 - h ^ 2) = r / 2 := by
    rw [hsq, sub_sub_cancel]
    exact sqrt_sq (by linarith)
  have h4 : √(4 - r ^ 2) = 2 * h := by
    rw [show 4 - r ^ 2 = (2 * h) ^ 2 by linear_combination -4 * hsq]
    exact sqrt_sq (by linarith)
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun y ↦ y * √(1 - y ^ 2) + arcsin y - r * y) (f' := fun y ↦ 2 * √(1 - y ^ 2) - r)
    (a := -h) (b := h) (by linarith) (by fun_prop) (fun y hy ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  · rw [key, commonArea, h4, arccos_eq_arcsin (by linarith), ← hh]
    simp only [neg_sq, h1, arcsin_neg]
    ring
  · have hy2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2, sq_nonneg (r / 2)]
    have hs : √(1 - y ^ 2) ≠ 0 := (sqrt_pos.2 hy2).ne'
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(2 * y)) y := by
      simpa using ((hasDerivAt_pow 2 y).const_sub 1)
    have := (((hasDerivAt_id y).mul (hd.sqrt hy2.ne')).add
      (hasDerivAt_arcsin (by nlinarith) (by nlinarith))).sub ((hasDerivAt_id y).const_mul r)
    refine this.congr_deriv ?_
    have hs2 : √(1 - y ^ 2) ^ 2 = 1 - y ^ 2 := sq_sqrt hy2.le
    simp only [id]
    field_simp
    linear_combination -hs2

/-- The area common to the unit discs with centres `(0, 0)` and `(0, r)`. -/
private theorem volume_lens_prod {r : ℝ} (hr : 0 ≤ r) :
    volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1 ∧ p.1 ^ 2 + (p.2 - r) ^ 2 < 1} =
      ENNReal.ofReal (commonArea r) := by
  set h := √(1 - (r / 2) ^ 2) with hh
  have h0 : 0 ≤ h := sqrt_nonneg _
  have hset : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1 ∧ p.1 ^ 2 + (p.2 - r) ^ 2 < 1} =
      regionBetween (fun y ↦ r - √(1 - y ^ 2)) (fun y ↦ √(1 - y ^ 2)) (Ioo (-h) h) := by
    ext ⟨y, x⟩
    simp only [mem_ofPred_eq, regionBetween, mem_Ioo]
    constructor
    · rintro ⟨h₁, h₂⟩
      have h₃ := sq_lt.1 (show y ^ 2 < 1 - (r / 2) ^ 2 by nlinarith [sq_nonneg (x - r / 2)])
      have h₄ := sq_lt.1 (show x ^ 2 < 1 - y ^ 2 by linarith)
      have h₅ := sq_lt.1 (show (x - r) ^ 2 < 1 - y ^ 2 by linarith)
      exact ⟨h₃, by linarith [h₅.1], h₄.2⟩
    · rintro ⟨-, h₁, h₂⟩
      have h₃ := sq_lt.2 (show -√(1 - y ^ 2) < x ∧ x < √(1 - y ^ 2) from ⟨by linarith, h₂⟩)
      have h₄ := sq_lt.2 (show -√(1 - y ^ 2) < x - r ∧ x - r < √(1 - y ^ 2) from
        ⟨by linarith, by linarith⟩)
      exact ⟨by linarith, by linarith⟩
  rw [hset, Measure.volume_eq_prod, volume_regionBetween_eq_integral
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self)
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self) measurableSet_Ioo]
  · rw [← integral_width hr, intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo]
    congr 2 with y
    simp only [Pi.sub_apply]
    ring
  · intro y hy
    have h₁ : y ^ 2 < 1 - (r / 2) ^ 2 := sq_lt.2 hy
    have h₂ : r / 2 ≤ √(1 - y ^ 2) := le_sqrt_of_sq_le (by linarith)
    linarith

/-- The area common to the unit discs with centres `0` and `w`. -/
theorem volume_ball_zero_inter_ball (w : ℂ) :
    volume (Metric.ball (0 : ℂ) 1 ∩ Metric.ball w 1) = ENNReal.ofReal (commonArea ‖w‖) := by
  obtain ⟨c, hc⟩ : ∃ c : Circle, rotation c (‖w‖ * Complex.I) = w := by
    refine ⟨Circle.exp (Complex.arg w - π / 2), ?_⟩
    have : Complex.exp ((Complex.arg w - π / 2 : ℝ) * Complex.I) * Complex.I =
        Complex.exp (Complex.arg w * Complex.I) := by
      nth_rewrite 2 [← Complex.exp_pi_div_two_mul_I]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [rotation_apply, Circle.coe_exp, mul_left_comm, this, Complex.norm_mul_exp_arg_mul_I]
  have hpre : rotation c ⁻¹' (Metric.ball (0 : ℂ) 1 ∩ Metric.ball w 1) =
      Complex.measurableEquivRealProd ⁻¹'
        {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1 ∧ p.1 ^ 2 + (p.2 - ‖w‖) ^ 2 < 1} := by
    rw [preimage_inter, LinearIsometryEquiv.preimage_ball, LinearIsometryEquiv.preimage_ball,
      map_zero, (rotation c).symm_apply_eq.2 hc.symm]
    ext z
    simp only [mem_inter_iff, Metric.mem_ball, dist_eq_norm, Complex.norm_def, Complex.normSq_apply,
      sqrt_lt' one_pos, mem_preimage, mem_ofPred_eq, Complex.measurableEquivRealProd_apply]
    simp [sq]
  have hopen : IsOpen {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1 ∧ p.1 ^ 2 + (p.2 - ‖w‖) ^ 2 < 1} := by
    refine .and (isOpen_lt ?_ ?_) (isOpen_lt ?_ ?_) <;> fun_prop
  rw [← volume_lens_prod (norm_nonneg w), ← (rotation c).measurePreserving.measure_preimage
      (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet, hpre,
    Complex.volume_preserving_equiv_real_prod.measure_preimage
      hopen.measurableSet.nullMeasurableSet]

/-- **The area common to two unit discs** depends only on the distance of the centres. -/
theorem volume_ball_inter_ball (z w : ℂ) :
    volume (Metric.ball z 1 ∩ Metric.ball w 1) = ENNReal.ofReal (commonArea (dist z w)) := by
  rw [dist_comm, dist_eq_norm, ← volume_ball_zero_inter_ball, ← measure_preimage_add volume z]
  congr 1
  ext u
  simp only [mem_preimage, mem_inter_iff, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
    sub_zero]
  rw [show z + u - w = u - (w - z) by ring]

/-- The common area is nonnegative. -/
theorem commonArea_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ commonArea r := by
  rcases le_total 2 r with h | h
  · exact (commonArea_of_two_le h).ge
  · have h₀ := arccos_nonneg (r / 2)
    have h₁ := arccos_le_pi (r / 2)
    have := commonArea_two_mul_cos (s := 2 * arccos (r / 2)) (by linarith) (by linarith)
    rw [mul_div_cancel_left₀ _ two_ne_zero, cos_arccos (by linarith) (by linarith),
      mul_div_cancel₀ _ two_ne_zero] at this
    rw [this]
    exact sub_nonneg.2 (sin_le (by linarith))

/-- The volume of the positions of a point `w` in the disc of radius `R` and of `m` points in the
common part of the unit discs with centres `0` and `w`. -/
theorem volume_real_inter_discs (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    volume.real {p : ℂ × (Fin m → ℂ) | ‖p.1‖ < R ∧ ∀ i, ‖p.2 i‖ < 1 ∧ ‖p.2 i - p.1‖ < 1} =
      2 * π * ∫ r in 0..R, r * commonArea r ^ m := by
  have hopen : IsOpen {p : ℂ × (Fin m → ℂ) | ‖p.1‖ < R ∧ ∀ i, ‖p.2 i‖ < 1 ∧ ‖p.2 i - p.1‖ < 1} := by
    refine .and (isOpen_lt (by fun_prop) (by fun_prop)) ?_
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ .and (isOpen_lt ?_ ?_) (isOpen_lt ?_ ?_) <;> fun_prop
  set F : ℝ → ℝ := (Iio R).indicator fun r ↦ commonArea r ^ m with hF
  have hsec : ∀ w : ℂ, volume (Prod.mk w ⁻¹' {p : ℂ × (Fin m → ℂ) | ‖p.1‖ < R ∧
      ∀ i, ‖p.2 i‖ < 1 ∧ ‖p.2 i - p.1‖ < 1}) = ENNReal.ofReal (F ‖w‖) := by
    intro w
    by_cases hw : ‖w‖ < R
    · have : Prod.mk w ⁻¹' {p : ℂ × (Fin m → ℂ) | ‖p.1‖ < R ∧
          ∀ i, ‖p.2 i‖ < 1 ∧ ‖p.2 i - p.1‖ < 1} =
          Set.pi univ fun _ ↦ Metric.ball (0 : ℂ) 1 ∩ Metric.ball w 1 := by
        ext u
        simp [hw, dist_eq_norm]
      rw [this, volume_pi_pi]
      simp [hF, hw, volume_ball_zero_inter_ball,
        ENNReal.ofReal_pow (commonArea_nonneg (norm_nonneg w))]
    · simp [hF, hw]
  have hF0 : ∀ w : ℂ, 0 ≤ F ‖w‖ := fun w ↦
    indicator_apply_nonneg fun _ ↦ pow_nonneg (commonArea_nonneg (norm_nonneg w)) m
  have hFm : Measurable F :=
    (continuous_commonArea.measurable.pow_const m).indicator measurableSet_Iio
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_apply hopen.measurableSet]
  simp only [hsec]
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0)
    (hFm.comp measurable_norm).aestronglyMeasurable, integral_fun_norm_addHaar volume F,
    intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo, ← Ioi_inter_Iio,
    ← setIntegral_indicator measurableSet_Iio, Complex.finrank_real_complex]
  have hball : volume.real (Metric.ball (0 : ℂ) 1) = π := by simp [measureReal_def]
  rw [hball, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 2 with r
  by_cases hr : r < R <;> simp [hF, hr]

/-- The substitution `r = 2 cos (s / 2)` in the moments of the common area. -/
theorem integral_mul_commonArea_pow (m : ℕ) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ : σ ≤ π) :
    ∫ r in 0..2 * cos (σ / 2), r * commonArea r ^ m = ∫ s in σ..π, sin s * (s - sin s) ^ m := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := π) (b := σ)
    (f := fun s ↦ 2 * cos (s / 2)) (f' := fun s ↦ -sin (s / 2))
    (g := fun r ↦ r * commonArea r ^ m) (fun s _ ↦ ?_) (by fun_prop)
    (continuous_id.mul (continuous_commonArea.pow m))
  · rw [cos_pi_div_two, mul_zero] at h
    rw [← h, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hσ] at hs
    simp only [Function.comp_apply]
    rw [commonArea_two_mul_cos (hσ₀.trans hs.1) (by linarith [hs.2, pi_pos])]
    have hsin : sin s = 2 * sin (s / 2) * cos (s / 2) := by
      rw [← sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
    rw [hsin]
    ring
  · have := ((hasDerivAt_id s).div_const 2).cos.const_mul 2
    refine this.congr_deriv ?_
    simp only [id]
    ring

private theorem integral_sin_mul_sub_sin (σ : ℝ) :
    ∫ s in σ..π, sin s * (s - sin s) ^ 1 =
      π / 2 - (-(σ * cos σ) + sin σ - σ / 2 + sin σ * cos σ / 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ -(s * cos s) + sin s - s / 2 + sin s * cos s / 2) (fun s _ ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp only [cos_pi, sin_pi]
    ring
  · have := ((((hasDerivAt_id s).mul (hasDerivAt_cos s)).neg.add (hasDerivAt_sin s)).sub
      ((hasDerivAt_id s).div_const 2)).add (((hasDerivAt_sin s).mul (hasDerivAt_cos s)).div_const 2)
    refine this.congr_deriv ?_
    simp only [id]
    linear_combination (1 / 2 : ℝ) * sin_sq_add_cos_sq s

private theorem integral_sin_mul_sub_sin_sq (σ : ℝ) :
    ∫ s in σ..π, sin s * (s - sin s) ^ 2 =
      π ^ 2 / 2 - 5 / 6 - (-(σ ^ 2 * cos σ) + 2 * (σ * sin σ) + cos σ - σ ^ 2 / 2 +
        σ * (sin σ * cos σ) + cos σ ^ 2 / 2 + cos σ ^ 3 / 3) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ -(s ^ 2 * cos s) + 2 * (s * sin s) + cos s - s ^ 2 / 2 +
      s * (sin s * cos s) + cos s ^ 2 / 2 + cos s ^ 3 / 3) (fun s _ ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp only [cos_pi, sin_pi]
    ring
  · have hs := hasDerivAt_sin s
    have hc := hasDerivAt_cos s
    have hi := hasDerivAt_id s
    have := (((((((hi.pow 2).mul hc).neg.add ((hi.mul hs).const_mul 2)).add hc).sub
      ((hi.pow 2).div_const 2)).add (hi.mul (hs.mul hc))).add ((hc.pow 2).div_const 2)).add
      ((hc.pow 3).div_const 3)
    refine this.congr_deriv ?_
    simp only [id, Pi.pow_apply, Pi.mul_apply]
    linear_combination (s - sin s) * sin_sq_add_cos_sq s

private theorem cos_two_pi_div_three : cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]

private theorem sin_two_pi_div_three : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

private theorem two_mul_cos_eq_one : 2 * cos (2 * π / 3 / 2) = 1 := by
  rw [show 2 * π / 3 / 2 = π / 3 by ring, cos_pi_div_three]
  norm_num

/-- The first moment of the common area over the distances up to one. -/
theorem integral_mul_commonArea_one :
    ∫ r in (0 : ℝ)..1, r * commonArea r ^ 1 = π / 2 - 3 * √3 / 8 := by
  have h := integral_mul_commonArea_pow 1 (σ := 2 * π / 3) (by positivity) (by linarith [pi_pos])
  rw [two_mul_cos_eq_one] at h
  rw [h, integral_sin_mul_sub_sin, cos_two_pi_div_three, sin_two_pi_div_three]
  ring

/-- The first moment of the square of the common area. -/
theorem integral_mul_commonArea_sq_two :
    ∫ r in (0 : ℝ)..2, r * commonArea r ^ 2 = π ^ 2 / 2 - 8 / 3 := by
  have h := integral_mul_commonArea_pow 2 le_rfl pi_pos.le
  rw [zero_div, cos_zero, mul_one] at h
  rw [h, integral_sin_mul_sub_sin_sq, cos_zero, sin_zero]
  ring

/-- The first moment of the square of the common area over the distances up to one. -/
theorem integral_mul_commonArea_sq_one :
    ∫ r in (0 : ℝ)..1, r * commonArea r ^ 2 = π ^ 2 / 2 - √3 * π / 2 - 5 / 12 := by
  have h := integral_mul_commonArea_pow 2 (σ := 2 * π / 3) (by positivity) (by linarith [pi_pos])
  rw [two_mul_cos_eq_one] at h
  rw [h, integral_sin_mul_sub_sin_sq, cos_two_pi_div_three, sin_two_pi_div_three]
  ring

end DiscIntersection
