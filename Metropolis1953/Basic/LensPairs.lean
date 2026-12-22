module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Metropolis1953.Basic.TripleIntersection

/-! # The pairs of points of a lens

The lens is the common part of the unit discs of the plane around `0` and `1`. The volume of the
pairs of its points at a distance less than one, `measureReal_lens_pairs`, is the integral over the
lens of the area common to three discs. In polar coordinates around `0`, the points `u` whose disc
does not contain the lens make up two intervals of angles of the length `π / 3` on each circle.

With `volume_similar`, this gives the volume of the triples of points for which a given pair among
them and the origin is at the longest distance. -/

@[expose] public section

namespace DiscIntersection

open MeasureTheory Real Set

/-- The points of the common part of the discs around `0` and `1` that are not in the disc around
`(1 - √3 i) / 2`, a common point of the boundaries. -/
private noncomputable def upperPart : Set ℂ :=
  Metric.ball 0 1 ∩ Metric.ball 1 1 ∩ {u | 0 ≤ u.re ^ 2 - u.re + u.im ^ 2 + √3 * u.im}

private theorem mem_upperPart_iff (u : ℂ) : u ∈ upperPart ↔ (u.re ^ 2 + u.im ^ 2 < 1 ∧
    (u.re - 1) ^ 2 + u.im ^ 2 < 1) ∧ 0 ≤ u.re ^ 2 - u.re + u.im ^ 2 + √3 * u.im := by
  simp only [upperPart, mem_inter_iff, mem_ball_one_iff, Complex.zero_re, Complex.zero_im,
    Complex.one_re, Complex.one_im, sub_zero, mem_ofPred_eq]

private theorem measurableSet_upperPart : MeasurableSet upperPart :=
  (measurableSet_ball.inter measurableSet_ball).inter
    (measurableSet_le measurable_const (by fun_prop))

private theorem im_pos_of_mem_upperPart {u : ℂ} (hu : u ∈ upperPart) : 0 < u.im := by
  obtain ⟨⟨h0, h1⟩, hz⟩ := (mem_upperPart_iff u).1 hu
  by_contra! h
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h4 : 1 < √3 := lt_sqrt_of_sq_lt (by norm_num)
  have h5 : -1 < u.im := by nlinarith
  have h6 : 0 < u.re := by nlinarith
  have h7 : u.re < 1 := by nlinarith
  nlinarith [mul_pos h6 (sub_pos.2 h7),
    mul_nonneg (neg_nonneg.2 h) (show 0 ≤ √3 + u.im by linarith)]

/-- The angles at which the circle of radius `r` around `0` is in `upperPart`. -/
private theorem polar_mem_upperPart_iff {r φ : ℝ} (hr : 0 < r) (hφ : φ ∈ Ioo (-π) π) :
    Complex.polarCoord.symm (r, φ) ∈ upperPart ↔
      r < 1 ∧ arccos (r / 2) - π / 3 ≤ φ ∧ φ < arccos (r / 2) := by
  have hre : (Complex.polarCoord.symm (r, φ)).re = r * cos φ := by
    simp [Complex.polarCoord_symm_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have him : (Complex.polarCoord.symm (r, φ)).im = r * sin φ := by
    simp [Complex.polarCoord_symm_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hsc := sin_sq_add_cos_sq φ
  have e1 : (r * cos φ) ^ 2 + (r * sin φ) ^ 2 = r ^ 2 := by linear_combination r ^ 2 * hsc
  have e2 : (r * cos φ - 1) ^ 2 + (r * sin φ) ^ 2 < 1 ↔ r / 2 < cos φ := by
    rw [show (r * cos φ - 1) ^ 2 + (r * sin φ) ^ 2 = r * (r - 2 * cos φ) + 1 by
      linear_combination r ^ 2 * hsc, add_lt_iff_neg_right]
    constructor <;> intro h
    · linarith [neg_of_mul_neg_right h hr.le]
    · exact mul_neg_of_pos_of_neg hr (by linarith)
  have e3 : 0 ≤ (r * cos φ) ^ 2 - r * cos φ + (r * sin φ) ^ 2 + √3 * (r * sin φ) ↔
      cos (φ + π / 3) ≤ r / 2 := by
    rw [cos_add, cos_pi_div_three, sin_pi_div_three,
      show (r * cos φ) ^ 2 - r * cos φ + (r * sin φ) ^ 2 + √3 * (r * sin φ) =
        r * (r - cos φ + √3 * sin φ) by linear_combination r ^ 2 * hsc,
      mul_nonneg_iff_of_pos_left hr]
    constructor <;> intro h <;> linarith
  rw [mem_upperPart_iff, hre, him, e1, e2, e3]
  rw [show r ^ 2 < 1 ↔ r < 1 by constructor <;> intro h <;> nlinarith]
  have ha : r < 1 → π / 3 < arccos (r / 2) ∧ arccos (r / 2) < π / 2 := by
    intro h
    refine ⟨?_, by rw [arccos_lt_pi_div_two]; positivity⟩
    have : arccos (1 / 2) = π / 3 := by
      rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]
    rw [← this]
    exact strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith)
  have hcos : cos (arccos (r / 2)) = r / 2 ∨ ¬ r < 1 := by
    by_cases h : r < 1
    · exact Or.inl (cos_arccos (by linarith) (by linarith))
    · exact Or.inr h
  constructor
  · rintro ⟨⟨h, h₂⟩, h₃⟩
    obtain ⟨a₁, a₂⟩ := ha h
    have hc := hcos.resolve_right (not_not.2 h)
    rw [← hc] at h₂ h₃
    have h₄ : |φ| < arccos (r / 2) := by
      rw [← cos_abs φ] at h₂
      exact lt_of_not_ge fun h' ↦ h₂.not_ge
        (cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (abs_lt.2 hφ).le h')
    rw [abs_lt] at h₄
    refine ⟨h, ?_, h₄.2⟩
    by_contra! h₅
    refine h₃.not_gt ?_
    rw [← cos_abs (φ + π / 3)]
    refine cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (arccos_le_pi _) ?_
    rw [abs_lt]
    constructor <;> linarith [pi_pos]
  · rintro ⟨h, h₂, h₃⟩
    obtain ⟨a₁, a₂⟩ := ha h
    have hc := hcos.resolve_right (not_not.2 h)
    refine ⟨⟨h, ?_⟩, ?_⟩
    · refine hc.symm.trans_lt ?_
      rw [← cos_abs φ]
      exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (arccos_le_pi _)
        (abs_lt.2 ⟨by linarith, h₃⟩)
    · exact (cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith) (by linarith)).trans_eq
        hc

/-- The integral over `upperPart` in polar coordinates around `0`: the angles make up an interval of
the length `π / 3` on each circle. -/
private theorem integral_upperPart (c : ℝ) :
    ∫ u, upperPart.indicator (fun u ↦ c - commonArea ‖u‖ - u.im / 2) u =
      ∫ r in (0 : ℝ)..1, (r * (c - commonArea r) * (π / 3) -
        r ^ 2 / 2 * (cos (arccos (r / 2) - π / 3) - cos (arccos (r / 2)))) := by
  set H : ℝ × ℝ → ℝ := fun p ↦ p.1 * (c - commonArea p.1 - p.1 * sin p.2 / 2) with hH
  set Q : Set (ℝ × ℝ) := {p | (0 < p.1 ∧ p.1 < 1) ∧ arccos (p.1 / 2) - π / 3 ≤ p.2 ∧
    p.2 < arccos (p.1 / 2)} with hQ
  have hHc : Continuous H := by
    have := continuous_commonArea
    fun_prop
  have hQm : MeasurableSet Q := by
    have hα : Measurable fun p : ℝ × ℝ ↦ arccos (p.1 / 2) := by fun_prop
    exact ((measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_fst).inter
      (measurableSet_lt measurable_fst (measurable_const (a := (1 : ℝ))))).inter
      ((measurableSet_le (hα.sub_const (π / 3)) measurable_snd).inter
        (measurableSet_lt measurable_snd hα))
  have hQπ : ∀ p ∈ Q, p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π := by
    rintro ⟨r, φ⟩ ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    have := arccos_nonneg (r / 2)
    have h : arccos (r / 2) < π / 2 := by rw [arccos_lt_pi_div_two]; positivity
    exact ⟨h₁, by simp only at h₃ ⊢; linarith [pi_pos], by simp only at h₄ ⊢; linarith [pi_pos]⟩
  have hint : Integrable (Q.indicator H) := by
    rw [integrable_indicator_iff hQm]
    refine (hHc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (s := Q) (t := Icc (0 : ℝ) 1 ×ˢ Icc (-π) π) fun p hp ↦ ?_
    have := hQπ p hp
    exact ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨this.2.1.le, this.2.2.le⟩⟩
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target,
    ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
  have h1 : (Ioi (0 : ℝ) ×ˢ Ioo (-π) π).indicator (fun p : ℝ × ℝ ↦ p.1 •
      upperPart.indicator (fun u ↦ c - commonArea ‖u‖ - u.im / 2) (Complex.polarCoord.symm p)) =
      Q.indicator H := by
    ext ⟨r, φ⟩
    by_cases hp : (r, φ) ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π
    · have hr : 0 < r := hp.1
      have hm := polar_mem_upperPart_iff hr hp.2
      rw [indicator_of_mem hp]
      by_cases hq : (r, φ) ∈ Q
      · rw [indicator_of_mem hq, indicator_of_mem (hm.2 ⟨hq.1.2, hq.2⟩),
          Complex.norm_polarCoord_symm, abs_of_pos hr]
        simp [hH, Complex.polarCoord_symm_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]
      · rw [indicator_of_notMem hq, indicator_of_notMem fun h ↦ hq ⟨⟨hr, (hm.1 h).1⟩, (hm.1 h).2⟩,
          smul_zero]
    · rw [indicator_of_notMem hp, indicator_of_notMem fun h ↦ hp (hQπ _ h)]
  rw [h1, Measure.volume_eq_prod, integral_prod _ hint, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
  congr 1 with r
  by_cases hr : r ∈ Ioo (0 : ℝ) 1
  · have h2 : ∀ φ, Q.indicator H (r, φ) =
        (Ico (arccos (r / 2) - π / 3) (arccos (r / 2))).indicator (fun φ ↦ H (r, φ)) φ := by
      intro φ
      have : (r, φ) ∈ Q ↔ φ ∈ Ico (arccos (r / 2) - π / 3) (arccos (r / 2)) :=
        ⟨fun h ↦ h.2, fun h ↦ ⟨hr, h⟩⟩
      by_cases h : (r, φ) ∈ Q
      · rw [indicator_of_mem h, indicator_of_mem (this.1 h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt this.2 h)]
    have hle : arccos (r / 2) - π / 3 ≤ arccos (r / 2) := by linarith [pi_pos]
    simp only [h2]
    rw [indicator_of_mem hr, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
    have h3 : ∀ φ, H (r, φ) = r * (c - commonArea r) - r ^ 2 / 2 * sin φ := fun φ ↦ by
      simp only [hH]
      ring
    simp only [h3]
    rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_sin,
      smul_eq_mul]
    ring
  · have h2 : ∀ φ, Q.indicator H (r, φ) = 0 := fun φ ↦
      indicator_of_notMem (s := Q) (fun h : (r, φ) ∈ Q ↦ hr h.1) H
    simp [h2, indicator_of_notMem hr]

/-- The integral of `r² √(4 - r²)`. -/
private theorem integral_sq_mul_sqrt :
    ∫ r in (0 : ℝ)..1, r ^ 2 * √(4 - r ^ 2) = π / 3 - √3 / 4 := by
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun r ↦ r * (r ^ 2 - 2) / 4 * √(4 - r ^ 2) + 2 * arcsin (r / 2))
    (f' := fun r ↦ r ^ 2 * √(4 - r ^ 2)) (a := 0) (b := 1) zero_le_one (by fun_prop)
    (fun r hr ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
  · have h : arcsin (1 / 2) = π / 6 := by
      rw [← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
    rw [key, h, show (4 : ℝ) - 1 ^ 2 = 3 by norm_num]
    simp
    ring
  · have h1 : 0 < 4 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hs : √(4 - r ^ 2) ≠ 0 := (sqrt_pos.2 h1).ne'
    have hs2 : √(4 - r ^ 2) ^ 2 = 4 - r ^ 2 := sq_sqrt h1.le
    have hd : HasDerivAt (fun r : ℝ ↦ 4 - r ^ 2) (-(2 * r)) r := by
      simpa using ((hasDerivAt_pow 2 r).const_sub 4)
    have hp : HasDerivAt (fun r : ℝ ↦ r * (r ^ 2 - 2) / 4) ((3 * r ^ 2 - 2) / 4) r := by
      refine (((hasDerivAt_id r).mul ((hasDerivAt_pow 2 r).sub_const 2)).div_const 4).congr_deriv ?_
      simp
      ring
    have ha := ((hasDerivAt_arcsin (x := r / 2) (by linarith [hr.1]) (by linarith [hr.2])).comp r
      ((hasDerivAt_id r).div_const 2)).const_mul 2
    have hs3 : √(1 - (r / 2) ^ 2) = √(4 - r ^ 2) / 2 := by
      rw [show 1 - (r / 2) ^ 2 = (√(4 - r ^ 2) / 2) ^ 2 by linear_combination (-1 / 4) * hs2]
      exact sqrt_sq (by positivity)
    refine ((hp.mul (hd.sqrt h1.ne')).add ha).congr_deriv ?_
    rw [hs3]
    field_simp
    linear_combination -(r ^ 2 + 2) * hs2

/-- The area common to two unit discs, each with its centre on the boundary of the other. -/
theorem commonArea_one : commonArea 1 = 2 * π / 3 - √3 / 2 := by
  have h : arccos (1 / 2) = π / 3 := by
    rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]
  rw [commonArea, h, show (4 : ℝ) - 1 ^ 2 = 3 by norm_num]
  ring

/-- The integral of the function to which the symmetry of the lens reduces the area of the part of
the lens outside of the disc around `u`. -/
private theorem integral_upperPart_eq :
    ∫ u, upperPart.indicator (fun u ↦ (commonArea 1 + π) / 2 - commonArea ‖u‖ - u.im / 2) u =
      -π ^ 2 / 36 + √3 * π / 24 + 1 / 8 := by
  have h2 : ∀ r ∈ uIcc (0 : ℝ) 1, r * ((commonArea 1 + π) / 2 - commonArea r) * (π / 3) -
      r ^ 2 / 2 * (cos (arccos (r / 2) - π / 3) - cos (arccos (r / 2))) =
      (commonArea 1 + π) / 2 * (π / 3) * r - π / 3 * (r * commonArea r ^ 1) -
        √3 / 8 * (r ^ 2 * √(4 - r ^ 2)) + 1 / 8 * r ^ 3 := by
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    have h4 : √(1 - (r / 2) ^ 2) = √(4 - r ^ 2) / 2 := by
      rw [show 1 - (r / 2) ^ 2 = (4 - r ^ 2) / 2 ^ 2 by ring, sqrt_div (by nlinarith [hr.1, hr.2]),
        sqrt_sq zero_le_two]
    rw [cos_sub, cos_arccos (by linarith [hr.1]) (by linarith [hr.2]), sin_arccos, h4,
      cos_pi_div_three, sin_pi_div_three]
    ring
  have hc := continuous_commonArea
  rw [integral_upperPart, intervalIntegral.integral_congr h2, intervalIntegral.integral_add,
    intervalIntegral.integral_sub, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_mul_commonArea_one, integral_sq_mul_sqrt, integral_id, integral_pow, commonArea_one]
  · have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
    norm_num
    linear_combination (1 / 32) * h3
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The integral of a function over the plane does not change under the complex conjugation. -/
private theorem integral_comp_conj (F : ℂ → ℝ) : ∫ u, F (starRingEnd ℂ u) = ∫ u, F u :=
  Complex.conjLIE.measurePreserving.integral_comp
    Complex.conjLIE.toHomeomorph.measurableEmbedding F

private theorem integrable_comp_conj {F : ℂ → ℝ} (hF : Integrable F) :
    Integrable fun u ↦ F (starRingEnd ℂ u) := by
  have h := Complex.conjLIE.measurePreserving.integrable_comp_of_integrable hF
  simpa only [Function.comp_def, Complex.conjLIE_apply] using h

/-- The integral over the plane does not change under the reflection `u ↦ 1 - ū`. -/
private theorem integral_comp_one_sub_conj (F : ℂ → ℝ) :
    ∫ u, F (1 - starRingEnd ℂ u) = ∫ u, F u := by
  rw [integral_comp_conj fun u ↦ F (1 - u), integral_sub_left_eq_self F volume 1]

private theorem integrable_comp_one_sub_conj {F : ℂ → ℝ} (hF : Integrable F) :
    Integrable fun u ↦ F (1 - starRingEnd ℂ u) :=
  integrable_comp_conj (F := fun u ↦ F (1 - u)) (hF.comp_sub_left 1)

private theorem integral_sub_sub_conj {F G : ℂ → ℝ} (hF : Integrable F) (hG : Integrable G) :
    ∫ u, (F u - G u - G (starRingEnd ℂ u)) = (∫ u, F u) - 2 * ∫ u, G u := by
  have h : Integrable fun u ↦ F u - G u := hF.sub hG
  rw [integral_sub h (integrable_comp_conj hG), integral_sub hF hG, integral_comp_conj G]
  ring

private theorem integrable_indicator_upperPart {g : ℂ → ℝ} (hg : Continuous g) :
    Integrable (upperPart.indicator g) := by
  rw [integrable_indicator_iff measurableSet_upperPart]
  exact (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    fun u hu ↦ Metric.ball_subset_closedBall hu.1.1

/-- The integral over `upperPart` of the area of the part of the lens outside of the disc around
`u`. -/
private theorem integral_upperPart_outside :
    ∫ u, upperPart.indicator (fun u ↦ (commonArea 1 + π - commonArea ‖u‖ - commonArea ‖u - 1‖ -
      u.im) / 2) u = -π ^ 2 / 36 + √3 * π / 24 + 1 / 8 := by
  set F : ℂ → ℝ := upperPart.indicator
    (fun u ↦ (commonArea 1 + π) / 2 - commonArea ‖u‖ - u.im / 2) with hF
  have hint : Integrable F := integrable_indicator_upperPart (by
    have := continuous_commonArea
    fun_prop)
  have hσ := integral_comp_one_sub_conj F
  have hmem : ∀ u, 1 - starRingEnd ℂ u ∈ upperPart ↔ u ∈ upperPart := by
    intro u
    rw [mem_upperPart_iff, mem_upperPart_iff]
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.sub_im, Complex.one_im,
      Complex.conj_im]
    ring_nf
    tauto
  have h : ∀ u, upperPart.indicator (fun u ↦ (commonArea 1 + π - commonArea ‖u‖ -
      commonArea ‖u - 1‖ - u.im) / 2) u = 1 / 2 * F u + 1 / 2 * F (1 - starRingEnd ℂ u) := by
    intro u
    by_cases hu : u ∈ upperPart
    · have hn : ‖1 - starRingEnd ℂ u‖ = ‖u - 1‖ := by
        rw [← Complex.norm_conj, norm_sub_rev]
        simp
      rw [hF, indicator_of_mem hu, indicator_of_mem hu, indicator_of_mem ((hmem u).2 hu), hn]
      simp
      ring
    · rw [hF, indicator_of_notMem hu, indicator_of_notMem hu,
        indicator_of_notMem (mt (hmem u).1 hu)]
      simp
  have hint' := integrable_comp_one_sub_conj hint
  simp only [h]
  rw [integral_add (hint.const_mul _) (hint'.const_mul _), integral_const_mul, integral_const_mul,
    hσ, hF, integral_upperPart_eq]
  ring

/-- The area common to the disc around `u` and to the lens, for every point `u` of the lens. -/
private theorem indicator_lens (u : ℂ) :
    (Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1).indicator
        (fun u ↦ volume.real (Metric.ball 0 1 ∩ Metric.ball 1 1 ∩ Metric.ball u 1)) u =
      (Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1).indicator (fun _ ↦ commonArea 1) u -
        upperPart.indicator (fun u ↦ (commonArea 1 + π - commonArea ‖u‖ - commonArea ‖u - 1‖ -
          u.im) / 2) u -
        upperPart.indicator (fun u ↦ (commonArea 1 + π - commonArea ‖u‖ - commonArea ‖u - 1‖ -
          u.im) / 2) (starRingEnd ℂ u) := by
  have hup : ∀ v : ℂ, v ∈ upperPart →
      volume.real (Metric.ball 0 1 ∩ Metric.ball 1 1 ∩ Metric.ball v 1) =
        commonArea 1 - (commonArea 1 + π - commonArea ‖v‖ - commonArea ‖v - 1‖ - v.im) / 2 := by
    intro v hv
    rw [measureReal_ball_inter_ball_inter_ball (im_pos_of_mem_upperPart hv) hv.1.1 hv.1.2 hv.2]
    ring
  have hconj : ∀ v : ℂ, v ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1 ↔
      starRingEnd ℂ v ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1 := by
    intro v
    simp only [mem_inter_iff, mem_ball_one_iff, Complex.conj_re, Complex.conj_im, Complex.zero_im,
      Complex.one_im, sub_zero, neg_sq]
  by_cases hu : u ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1
  · rw [indicator_of_mem hu, indicator_of_mem hu]
    by_cases h1 : u ∈ upperPart
    · have h2 : starRingEnd ℂ u ∉ upperPart := fun h ↦ by
        have := im_pos_of_mem_upperPart h
        have := im_pos_of_mem_upperPart h1
        simp only [Complex.conj_im] at *
        linarith
      rw [indicator_of_mem h1, indicator_of_notMem h2, hup u h1, sub_zero]
    · rw [indicator_of_notMem h1]
      by_cases h2 : starRingEnd ℂ u ∈ upperPart
      · rw [indicator_of_mem h2, sub_zero, ← hup _ h2,
          ← Complex.conjLIE.measurePreserving.measureReal_preimage ((measurableSet_ball.inter
            measurableSet_ball).inter measurableSet_ball).nullMeasurableSet]
        congr 1
        ext w
        simp
      · rw [indicator_of_notMem h2, sub_zero, sub_zero]
        have h : Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1 ∩ Metric.ball u 1 =
            Metric.ball 0 1 ∩ Metric.ball 1 1 := by
          rw [inter_eq_left]
          have h3 : ¬0 ≤ u.re ^ 2 - u.re + u.im ^ 2 + √3 * u.im := fun h ↦ h1 ⟨hu, h⟩
          have h4 : ¬0 ≤ (starRingEnd ℂ u).re ^ 2 - (starRingEnd ℂ u).re +
              (starRingEnd ℂ u).im ^ 2 + √3 * (starRingEnd ℂ u).im := fun h ↦
            h2 ⟨(hconj u).1 hu, h⟩
          simp only [Complex.conj_re, Complex.conj_im, neg_sq, not_le] at h3 h4
          exact ball_inter_ball_subset_ball hu.1 hu.2 h3 (by linarith)
        rw [h, measureReal_ball_inter_ball, dist_zero_left, norm_one]
  · have h1 : u ∉ upperPart := fun h ↦ hu h.1
    have h2 : starRingEnd ℂ u ∉ upperPart := fun h ↦ hu ((hconj u).2 h.1)
    simp only [indicator_of_notMem hu, indicator_of_notMem h1, indicator_of_notMem h2, sub_zero]

/-- **The volume of the pairs of points of the lens at a distance less than one.** The lens is the
common part of the unit discs around `0` and `1`. -/
theorem measureReal_lens_pairs :
    volume.real {p : ℂ × ℂ | p.1 ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1 ∧
      p.2 ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1 ∧ dist p.2 p.1 < 1} =
      (π ^ 2 - 3 * √3 / 2 * π + 1) / 2 := by
  set S := {p : ℂ × ℂ | p.1 ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1 ∧
      p.2 ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1 ∧ dist p.2 p.1 < 1} with hSdef
  have hL : MeasurableSet (Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1) :=
    measurableSet_ball.inter measurableSet_ball
  have hS : MeasurableSet S := (measurable_fst hL).inter ((measurable_snd hL).inter
    (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const))
  have hfin : volume S ≠ ⊤ := by
    refine ((measure_mono fun p hp ↦ ?_).trans_lt (measure_ball_lt_top (x := (0 : ℂ × ℂ))
      (r := 1))).ne
    rw [← ball_prod_same]
    exact ⟨hp.1.1, hp.2.1.1⟩
  have hsec : ∀ u : ℂ, ∫ w : ℂ, S.indicator (1 : ℂ × ℂ → ℝ) (u, w) =
      (Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1).indicator
        (fun u ↦ volume.real (Metric.ball 0 1 ∩ Metric.ball 1 1 ∩ Metric.ball u 1)) u := by
    intro u
    by_cases hu : u ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1
    · rw [indicator_of_mem hu, ← integral_indicator_one (hL.inter measurableSet_ball)]
      congr 1 with w
      have : (u, w) ∈ S ↔ w ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1 ∩ Metric.ball u 1 :=
        ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨hu, h.1, h.2⟩⟩
      by_cases h : (u, w) ∈ S
      · rw [indicator_of_mem h, indicator_of_mem (this.1 h)]
        rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (mt this.2 h)]
    · rw [indicator_of_notMem hu]
      simp only [indicator_of_notMem (s := S) (fun h : (u, _) ∈ S ↦ hu h.1), integral_zero]
  have hg := integrable_indicator_upperPart (g := fun u ↦ (commonArea 1 + π - commonArea ‖u‖ -
    commonArea ‖u - 1‖ - u.im) / 2) (by
      have := continuous_commonArea
      fun_prop)
  have hc : Integrable ((Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1).indicator
      fun _ ↦ commonArea 1) := (integrable_indicator_iff hL).2 (integrableOn_const
        ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne)
  have hi : Integrable (S.indicator (1 : ℂ × ℂ → ℝ)) :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfin)
  rw [← integral_indicator_one hS, Measure.volume_eq_prod, integral_prod _ hi]
  simp only [hsec, indicator_lens]
  rw [integral_sub_sub_conj hc hg, integral_upperPart_outside, integral_indicator_const _ hL,
    measureReal_ball_inter_ball, dist_zero_left, norm_one, smul_eq_mul, commonArea_one]
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  linear_combination (1 / 4) * h3

/-- The pairs of points of the closed lens at a distance of at most one have the same volume: the
boundaries are null sets. -/
theorem volume_closed_lens_pairs :
    volume {p : ℂ × ℂ | p.1 ∈ Metric.closedBall (0 : ℂ) 1 ∩ Metric.closedBall 1 1 ∧
      p.2 ∈ Metric.closedBall (0 : ℂ) 1 ∩ Metric.closedBall 1 1 ∧ dist p.2 p.1 ≤ 1} =
    volume {p : ℂ × ℂ | p.1 ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1 ∧
      p.2 ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1 ∧ dist p.2 p.1 < 1} := by
  have h : ∀ c : ℂ, ∀ᵐ u : ℂ, dist u c ≠ 1 := fun c ↦
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume c 1)
  have h1 : ∀ c : ℂ, ∀ᵐ p : ℂ × ℂ, dist p.1 c ≠ 1 := fun c ↦
    Measure.quasiMeasurePreserving_fst.ae (h c)
  have h2 : ∀ c : ℂ, ∀ᵐ p : ℂ × ℂ, dist p.2 c ≠ 1 := fun c ↦
    Measure.quasiMeasurePreserving_snd.ae (h c)
  have h3 : ∀ᵐ p : ℂ × ℂ, dist p.2 p.1 ≠ 1 := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae]
    · exact ae_of_all _ fun u ↦ h u
    · exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  refine measure_congr ?_
  filter_upwards [h1 0, h1 1, h2 0, h2 1, h3] with p a₁ a₂ a₃ a₄ a₅
  change ((dist p.1 0 ≤ 1 ∧ dist p.1 1 ≤ 1) ∧ (dist p.2 0 ≤ 1 ∧ dist p.2 1 ≤ 1) ∧
      dist p.2 p.1 ≤ 1) ↔
    ((dist p.1 0 < 1 ∧ dist p.1 1 < 1) ∧ (dist p.2 0 < 1 ∧ dist p.2 1 < 1) ∧ dist p.2 p.1 < 1)
  rw [a₁.le_iff_lt, a₂.le_iff_lt, a₃.le_iff_lt, a₄.le_iff_lt, a₅.le_iff_lt]

/-- The volume of a set of pairs of points of the plane after a similarity with the ratio `‖x‖`. -/
theorem volume_preimage_inv_smul {x : ℂ} (hx : x ≠ 0) {S : Set (ℂ × ℂ)} (hS : MeasurableSet S) :
    volume ((x⁻¹ • ·) ⁻¹' S) = ENNReal.ofReal (‖x‖ ^ 4) * volume S := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  let c : Circle := ⟨x / ‖x‖, by simp [Submonoid.unitSphere, hn]⟩
  have hc : (c : ℂ) = x / ‖x‖ := rfl
  have hpre : (x⁻¹ • ·) ⁻¹' S = (Prod.map (rotation c⁻¹) (rotation c⁻¹)) ⁻¹'
      ((‖x‖⁻¹ • ·) ⁻¹' S) := by
    ext p
    have hz : ∀ z : ℂ, ‖x‖⁻¹ • rotation c⁻¹ z = x⁻¹ • z := fun z ↦ by
      have hn' : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hn
      rw [rotation_apply, Circle.coe_inv, hc, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
      field_simp
    have : ‖x‖⁻¹ • Prod.map (rotation c⁻¹) (rotation c⁻¹) p = x⁻¹ • p := Prod.ext (hz _) (hz _)
    rw [mem_preimage, mem_preimage, mem_preimage, this]
  have hm : MeasurableSet ((‖x‖⁻¹ • ·) ⁻¹' S : Set (ℂ × ℂ)) := (measurable_const_smul _) hS
  have hmp := (rotation c⁻¹).measurePreserving.prod (rotation c⁻¹).measurePreserving
  rw [hpre, Measure.volume_eq_prod, hmp.measure_preimage hm.nullMeasurableSet,
    Measure.addHaar_preimage_smul (volume.prod volume) (inv_ne_zero hn)]
  congr 2
  simp [Module.finrank_prod]

/-- The triples `(x, p)`, with a point `x` of the unit disc and a pair of points `p` such that the
similarity that takes `x` to `1` takes `p` to a pair in `S`. -/
theorem volume_similar {S : Set (ℂ × ℂ)} (hS : MeasurableSet S) :
    volume {q : ℂ × ℂ × ℂ | ‖q.1‖ < 1 ∧ q.1⁻¹ • q.2 ∈ S} =
      ENNReal.ofReal (π / 3) * volume S := by
  have hm : MeasurableSet {q : ℂ × ℂ × ℂ | ‖q.1‖ < 1 ∧ q.1⁻¹ • q.2 ∈ S} := by
    have h : Measurable fun q : ℂ × ℂ × ℂ ↦ q.1⁻¹ • q.2 := by fun_prop
    exact (measurableSet_lt measurable_fst.norm (measurable_const (a := (1 : ℝ)))).inter (h hS)
  have hsec : ∀ᵐ x : ℂ, volume (Prod.mk x ⁻¹' {q : ℂ × ℂ × ℂ | ‖q.1‖ < 1 ∧ q.1⁻¹ • q.2 ∈ S}) =
      ENNReal.ofReal ((Iio 1).indicator (fun r ↦ r ^ 4) ‖x‖) * volume S := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (0 : ℂ))]
      with x hx
    by_cases h : ‖x‖ < 1
    · rw [indicator_of_mem (show ‖x‖ ∈ Iio 1 from h), ← volume_preimage_inv_smul hx hS]
      congr 1
      ext p
      simp [h]
    · rw [indicator_of_notMem (show ‖x‖ ∉ Iio 1 from h)]
      simp [h]
  have hF0 : ∀ r : ℝ, 0 ≤ (Iio 1).indicator (fun r : ℝ ↦ r ^ 4) r := fun r ↦
    indicator_apply_nonneg fun _ ↦ by positivity
  have hFm : Measurable ((Iio 1).indicator (fun r : ℝ ↦ r ^ 4)) :=
    (measurable_id.pow_const 4).indicator measurableSet_Iio
  have hm' : Measurable fun x : ℂ ↦ ENNReal.ofReal ((Iio 1).indicator (fun r ↦ r ^ 4) ‖x‖) :=
    (hFm.comp measurable_norm).ennreal_ofReal
  have hint : Integrable fun x : ℂ ↦ (Iio 1).indicator (fun r : ℝ ↦ r ^ 4) ‖x‖ := by
    have : (fun x : ℂ ↦ (Iio 1).indicator (fun r : ℝ ↦ r ^ 4) ‖x‖) =
        (Metric.ball 0 1).indicator fun x ↦ ‖x‖ ^ 4 := by
      ext x
      by_cases hx : ‖x‖ < 1 <;> simp [indicator, hx]
    rw [this, integrable_indicator_iff measurableSet_ball]
    exact ((continuous_norm.pow 4).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set Metric.ball_subset_closedBall
  have hball : volume.real (Metric.ball (0 : ℂ) 1) = π := measureReal_ball_one 0
  rw [Measure.volume_eq_prod, Measure.prod_apply hm, lintegral_congr_ae hsec,
    lintegral_mul_const _ hm',
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ hF0 _),
    integral_fun_norm_addHaar volume ((Iio 1).indicator (fun r : ℝ ↦ r ^ 4)), hball,
    Complex.finrank_real_complex]
  congr 2
  have h : ∀ r : ℝ, r ^ (2 - 1) • (Iio 1).indicator (fun r : ℝ ↦ r ^ 4) r =
      (Iio 1).indicator (fun r ↦ r ^ 5) r := by
    intro r
    by_cases hr : r ∈ Iio (1 : ℝ)
    · rw [indicator_of_mem hr, indicator_of_mem hr, smul_eq_mul]
      ring
    · rw [indicator_of_notMem hr, indicator_of_notMem hr, smul_zero]
  simp only [h]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp
  ring

end DiscIntersection
