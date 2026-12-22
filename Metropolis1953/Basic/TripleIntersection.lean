module

public import Metropolis1953.Basic.DiscIntersection

/-! # The area common to three unit discs

The area common to the unit discs around the points `0`, `1` and `u` of the plane, for `u` in the
lens, the common part of the discs around `0` and `1`. When the disc around `u` contains the two
corners `(1 ± √3 i) / 2` of the lens, it contains the lens. Otherwise the area is half the sum of
the areas common to two of the discs, less `π / 2`, plus the area of the triangle `0, 1, u`: the
lines through the sides of the triangle cut the union of the discs into the triangle, halves of the
unions of two discs, and sectors with the angles of the triangle. -/

@[expose] public section

namespace DiscIntersection

open MeasureTheory Real Set

/-- Membership in a unit disc, in coordinates. -/
theorem mem_ball_one_iff (z c : ℂ) :
    z ∈ Metric.ball c 1 ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_eq_norm, Complex.norm_def, Complex.normSq_apply, sqrt_lt' one_pos]
  simp [sq]

/-- A point of the triangle `0, 1, x + iy` is in the disc around `0`. -/
private theorem mem_disc_of_mem_triangle {x y p q : ℝ} (hy : 0 < y) (h0 : x ^ 2 + y ^ 2 < 1)
    (h1 : (x - 1) ^ 2 + y ^ 2 < 1) (a : 0 < q) (b : 0 < y * p - x * q)
    (c : 0 < (x - 1) * q - y * (p - 1)) : p ^ 2 + q ^ 2 < 1 := by
  have hx : 0 < x := by nlinarith
  have hp : 0 < p := by nlinarith [mul_pos hx a]
  have hqy : q < y := by nlinarith
  have h2 : y * p < y - (1 - x) * q := by nlinarith
  have h3 : (y * p) ^ 2 < (y - (1 - x) * q) ^ 2 := by
    have : 0 < y * p := by positivity
    gcongr
  have h4 : y ^ 2 * (p ^ 2 + q ^ 2) < y ^ 2 * 1 := by
    nlinarith [mul_pos a (sub_pos.2 hqy), mul_pos a a]
  exact lt_of_mul_lt_mul_left h4 (by positivity)

/-- Beyond the side `0, 1` of the triangle `0, 1, x + iy`, the disc around `x + iy` adds nothing to
the two other discs. -/
private theorem edge_zero_one {x y p q : ℝ} (hy : 0 < y) (h0 : x ^ 2 + y ^ 2 < 1)
    (h1 : (x - 1) ^ 2 + y ^ 2 < 1) (hz : 0 ≤ x ^ 2 - x + y ^ 2 + √3 * y)
    (a : q < 0) (hA : 1 ≤ p ^ 2 + q ^ 2) (hB : 1 ≤ (p - 1) ^ 2 + q ^ 2) :
    1 ≤ (p - x) ^ 2 + (q - y) ^ 2 := by
  have hx : 0 < x := by nlinarith
  have hx1 : x < 1 := by nlinarith
  have hyq : 0 < y * -q := mul_pos hy (by linarith)
  rcases lt_or_ge p 0 with hp | hp
  · nlinarith [mul_pos hx (neg_pos.2 hp)]
  rcases lt_or_ge 1 p with hp1 | hp1
  · nlinarith [mul_pos (sub_pos.2 hx1) (sub_pos.2 hp1)]
  have hq : √3 / 2 ≤ -q := by
    rw [div_le_iff₀ two_pos, Real.sqrt_le_left (by linarith)]
    rcases le_total p (1 / 2) with h | h <;> nlinarith
  have h5 := mul_le_mul_of_nonneg_left hq hy.le
  nlinarith [mul_nonneg (sub_nonneg.2 hx1.le) (sub_nonneg.2 hA),
    mul_nonneg hx.le (sub_nonneg.2 hB)]

/-- Beyond the side `0, x + iy` of the triangle `0, 1, x + iy`, and not beyond the side
`1, x + iy`, the disc around `1` adds nothing to the two other discs. -/
private theorem edge_zero_vertex {x y p q : ℝ} (hy : 0 < y) (h0 : x ^ 2 + y ^ 2 < 1)
    (h1 : (x - 1) ^ 2 + y ^ 2 < 1)
    (b : y * p - x * q < 0) (c : 0 < (x - 1) * q - y * (p - 1)) (hA : 1 ≤ p ^ 2 + q ^ 2)
    (hC : 1 ≤ (p - x) ^ 2 + (q - y) ^ 2) : 1 ≤ (p - 1) ^ 2 + q ^ 2 := by
  by_contra! hB
  have hx : 0 < x := by nlinarith
  have hx1 : x < 1 := by nlinarith
  have hp : 0 < p := by nlinarith
  have hq : 0 < q := by nlinarith [mul_pos hy hp]
  have hp1 : p < 1 := by nlinarith [mul_pos (sub_pos.2 hx1) hq]
  have h2 : y * q < p * (1 - x) := by nlinarith
  have h3 := mul_lt_mul_of_pos_left h2 hq
  have h4 : p * ((1 - x) * q) < p * (y * (1 - p)) := mul_lt_mul_of_pos_left (by linarith) hp
  have h5 : y * (q ^ 2) < y * (p * (1 - p)) := by nlinarith
  have h6 := lt_of_mul_lt_mul_left h5 hy.le
  nlinarith

/-- Beyond the two sides at the vertex `x + iy`, the common part of the discs around `0` and `1` is
in the disc around `x + iy`. -/
private theorem sector_vertex {x y p q : ℝ} (b : y * p - x * q < 0)
    (c : (x - 1) * q - y * (p - 1) < 0) (hy : 0 < y) (hA : p ^ 2 + q ^ 2 < 1)
    (hB : (p - 1) ^ 2 + q ^ 2 < 1) :
    (p - x) ^ 2 + (q - y) ^ 2 < 1 := by
  by_contra! hC
  have h1 : 0 < x * q - y * p := by linarith
  have h2 : 0 < y * (p - 1) - (x - 1) * q := by linarith
  have h3 : x * (p - x) + y * (q - y) < 0 := by nlinarith
  have h4 : (x - 1) * (p - x) + y * (q - y) < 0 := by nlinarith
  have h5 := mul_pos h1 (neg_pos.2 h4)
  have h6 := mul_pos h2 (neg_pos.2 h3)
  have h7 : y * ((p - x) ^ 2 + (q - y) ^ 2) < 0 := by linear_combination h5 + h6
  nlinarith

/-- A quarter of the lens is in the disc around `x + iy` when the corners of the lens are. -/
private theorem lens_subset_aux {x y p q : ℝ} (h0 : x ^ 2 + y ^ 2 < 1)
    (h1 : (x - 1) ^ 2 + y ^ 2 < 1)
    (hz : x ^ 2 - x + y ^ 2 + √3 * y < 0) (hA : p ^ 2 + q ^ 2 < 1) (hB : (p - 1) ^ 2 + q ^ 2 < 1)
    (hq : q ≤ 0) (hp : p ≤ 1 / 2) : (p - x) ^ 2 + (q - y) ^ 2 < 1 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  have hp0 : 0 < p := by nlinarith
  have hx0 : 0 < x := by nlinarith
  have hx1 : x < 1 := by nlinarith
  rcases le_total (√3 * p + q) 0 with h | h
  · have h4 : y ≤ √3 * (1 - x) := by
      by_contra! h4
      have h5 : (√3 * (1 - x)) ^ 2 < y ^ 2 := by
        have : 0 ≤ √3 * (1 - x) := mul_nonneg h30.le (by linarith)
        gcongr
      have h6 := mul_lt_mul_of_pos_left h4 h30
      nlinarith
    have h5 := mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h)
    have h6 : (p - √3 * q) / 2 < 1 := by nlinarith [sq_nonneg (√3 * p + q)]
    have h7 : 0 ≤ (p - √3 * q) / 2 := by nlinarith
    have h8 := mul_nonneg h7 (neg_nonneg.2 hz.le)
    have h9 := mul_pos (sub_pos.2 h6) (sub_pos.2 h0)
    nlinarith
  · obtain ⟨t, rfl⟩ : ∃ t, q = -(√3 * t) := ⟨-q / √3, by field_simp⟩
    have ht0 : 0 ≤ t := by nlinarith
    have htp : t ≤ p := by nlinarith
    have h4 : (1 - p - t) * (x ^ 2 + y ^ 2 - 1) + (p - t) * ((x - 1) ^ 2 + y ^ 2 - 1) +
        2 * t * (x ^ 2 - x + y ^ 2 + √3 * y) < 0 := by
      have h5 : (p - t) * ((x - 1) ^ 2 + y ^ 2 - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      rcases ht0.eq_or_lt with rfl | ht
      · nlinarith
      · nlinarith [mul_neg_of_pos_of_neg ht hz, mul_nonneg (show 0 ≤ 1 - p - t by linarith)
          (sub_nonneg.2 h0.le)]
    have h5 : 0 ≤ p + t - p ^ 2 - 3 * t ^ 2 := by nlinarith
    nlinarith

/-- The lens is in the disc around `x + iy` when its corners are. -/
private theorem lens_subset {x y p q : ℝ} (h0 : x ^ 2 + y ^ 2 < 1) (h1 : (x - 1) ^ 2 + y ^ 2 < 1)
    (hz : x ^ 2 - x + y ^ 2 + √3 * y < 0) (hz' : x ^ 2 - x + y ^ 2 - √3 * y < 0)
    (hA : p ^ 2 + q ^ 2 < 1) (hB : (p - 1) ^ 2 + q ^ 2 < 1) : (p - x) ^ 2 + (q - y) ^ 2 < 1 := by
  rcases le_total q 0 with hq | hq <;> rcases le_total p (1 / 2) with hp | hp
  · exact lens_subset_aux h0 h1 hz hA hB hq hp
  · have := lens_subset_aux (x := 1 - x) (y := y) (p := 1 - p) (q := q) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) hq (by linarith)
    linarith
  · have := lens_subset_aux (x := x) (y := -y) (p := p) (q := -q) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) hp
    linarith
  · have := lens_subset_aux (x := 1 - x) (y := -y) (p := 1 - p) (q := -q) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    linarith


/-- When the disc around a point `u` of the lens contains the corners `(1 ± √3 i) / 2`, it contains
the lens, the common part of the discs around `0` and `1`. -/
theorem ball_inter_ball_subset_ball {u : ℂ}
    (hz : u.re ^ 2 - u.re + u.im ^ 2 + √3 * u.im < 0)
    (hz' : u.re ^ 2 - u.re + u.im ^ 2 - √3 * u.im < 0) :
    Metric.ball 0 1 ∩ Metric.ball 1 1 ⊆ Metric.ball u 1 := by
  intro w hw
  simp only [mem_inter_iff, mem_ball_one_iff, Complex.zero_re, Complex.zero_im, Complex.one_re,
    Complex.one_im, sub_zero] at *
  refine lens_subset ?_ ?_ hz hz' hw.1 hw.2 <;>
    nlinarith [sq_nonneg u.re, sq_nonneg u.im, sq_nonneg (u.re - 1)]

/-- A line of the plane has no area. -/
theorem volume_line {a b : ℝ} (c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    volume {w : ℂ | a * w.re + b * w.im = c} = 0 := by
  let s : AffineSubspace ℝ ℂ :=
    { carrier := {w : ℂ | a * w.re + b * w.im = c}
      smul_vsub_vadd_mem' := fun t p q r hp hq hr ↦ by
        simp only [mem_ofPred_eq] at *
        simp
        linear_combination t * hp - t * hq + hr }
  refine Measure.addHaar_affineSubspace volume s fun hs ↦ ?_
  have hm : ∀ w : ℂ, a * w.re + b * w.im = c := fun w ↦ by
    have : w ∈ s := by rw [hs]; trivial
    exact this
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm Complex.I
  simp at h0 h1 h2
  rcases h with h | h
  · exact h (h1.trans h0.symm)
  · exact h (h2.trans h0.symm)

/-- The area of the unit disc. -/
theorem measureReal_ball_one (z : ℂ) : volume.real (Metric.ball z 1) = π := by
  simp [measureReal_def]

/-- The area common to two unit discs, as a real number. -/
theorem measureReal_ball_inter_ball (z w : ℂ) :
    volume.real (Metric.ball z 1 ∩ Metric.ball w 1) = commonArea (dist z w) := by
  rw [measureReal_def, volume_ball_inter_ball,
    ENNReal.toReal_ofReal (commonArea_nonneg dist_nonneg)]

/-- A line through the middle of the centres of two unit discs halves the area of their union. -/
private theorem volume_real_half (p q : ℂ) {f : ℂ → ℝ} (hf : Measurable f)
    (hsymm : ∀ w, f (p + q - w) = -f w) (h0 : volume {w | f w = 0} = 0) :
    volume.real ((Metric.ball p 1 ∪ Metric.ball q 1) ∩ {w | f w < 0}) =
      π - commonArea (dist p q) / 2 := by
  set U := Metric.ball p 1 ∪ Metric.ball q 1 with hU
  have hUm : MeasurableSet U := measurableSet_ball.union measurableSet_ball
  have hfin : volume U ≠ ⊤ := ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.2 ⟨measure_ball_lt_top, measure_ball_lt_top⟩)).ne
  have hneg : MeasurableSet {w | f w < 0} := measurableSet_lt hf measurable_const
  have h1 : volume.real U = 2 * π - commonArea (dist p q) := by
    have := measureReal_union_add_inter (μ := volume) (s := Metric.ball p 1)
      (measurableSet_ball (x := q) (ε := 1)) measure_ball_lt_top.ne measure_ball_lt_top.ne
    rw [measureReal_ball_one, measureReal_ball_one, measureReal_ball_inter_ball] at this
    linarith
  have h2 : volume.real (U ∩ {w | f w < 0}) = volume.real (U \ {w | f w < 0}) := by
    have hpre : (fun w ↦ p + q - w) ⁻¹' (U ∩ {w | f w < 0}) = U ∩ {w | 0 < f w} := by
      ext w
      simp only [hU, mem_preimage, mem_inter_iff, mem_union, Metric.mem_ball, dist_eq_norm,
        mem_ofPred_eq, hsymm, neg_lt_zero]
      rw [show p + q - w - p = -(w - q) by ring, show p + q - w - q = -(w - p) by ring, norm_neg,
        norm_neg, or_comm]
    rw [measureReal_def, ← (Measure.measurePreserving_sub_left volume (p + q)).measure_preimage
      (hUm.inter hneg).nullMeasurableSet, hpre, measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw
    refine and_congr_right fun _ ↦ ?_
    simp only [mem_ofPred_eq, not_lt] at hw ⊢
    exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (Ne.symm hw)⟩
  have h3 := measureReal_inter_add_sdiff (μ := volume) (s := U) hneg hfin
  linarith

/-- Two finite families of sets with the same number of members around almost every point have the
same total area. -/
private theorem sum_measureReal_congr {m n : ℕ} {s : Fin m → Set ℂ} {t : Fin n → Set ℂ}
    (hs : ∀ i, MeasurableSet (s i)) (ht : ∀ i, MeasurableSet (t i))
    (hs' : ∀ i, volume (s i) ≠ ⊤) (ht' : ∀ i, volume (t i) ≠ ⊤)
    (h : ∀ᵐ w, ∑ i, (s i).indicator (1 : ℂ → ℝ) w = ∑ i, (t i).indicator (1 : ℂ → ℝ) w) :
    ∑ i, volume.real (s i) = ∑ i, volume.real (t i) := by
  have key {k : ℕ} {r : Fin k → Set ℂ} (hr : ∀ i, MeasurableSet (r i))
      (hr' : ∀ i, volume (r i) ≠ ⊤) :
      ∑ i, volume.real (r i) = ∫ w, ∑ i, (r i).indicator (1 : ℂ → ℝ) w := by
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ ↦ (integral_indicator_one (hr i)).symm
    · exact fun i _ ↦ (integrable_indicator_iff (hr i)).2 (integrableOn_const (hr' i))
  rw [key hs hs', key ht ht', integral_congr_ae h]

/-- The area of the triangle `0, 1, x + iy`. -/
private theorem measureReal_triangle {x y : ℝ} (hy : 0 < y) :
    volume.real {w : ℂ | 0 < w.im ∧ 0 < y * w.re - x * w.im ∧
      0 < (x - 1) * w.im - y * (w.re - 1)} = y / 2 := by
  have hset : {w : ℂ | 0 < w.im ∧ 0 < y * w.re - x * w.im ∧
      0 < (x - 1) * w.im - y * (w.re - 1)} = Complex.measurableEquivRealProd ⁻¹' (Prod.swap ⁻¹'
        regionBetween (fun q ↦ x * q / y) (fun q ↦ 1 - (1 - x) * q / y) (Ioo 0 y)) := by
    ext w
    simp only [mem_ofPred_eq, mem_preimage, Complex.measurableEquivRealProd_apply,
      Prod.swap_prod_mk, regionBetween, mem_Ioo, div_lt_iff₀ hy, lt_sub_comm (a := w.re),
      one_sub_mul]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨⟨h₁, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h₁, _⟩, h₂, h₃⟩
      exact ⟨h₁, by linarith, by linarith⟩
  have hm : MeasurableSet (regionBetween (fun q ↦ x * q / y) (fun q ↦ 1 - (1 - x) * q / y)
      (Ioo 0 y)) := measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioo
  have hc : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f (Ioo 0 y) := fun f hf ↦
    hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [measureReal_def, hset, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurable_swap hm).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.measurePreserving_swap.measure_preimage hm.nullMeasurableSet,
    volume_regionBetween_eq_integral (hc _ (by fun_prop)) (hc _ (by fun_prop)) measurableSet_Ioo]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.le]
    have : ∫ q in 0..y, ((fun q ↦ 1 - (1 - x) * q / y) - fun q ↦ x * q / y) q = y / 2 := by
      have h : ∀ q, ((fun q ↦ 1 - (1 - x) * q / y) - fun q ↦ x * q / y) q = 1 - y⁻¹ * q := by
        intro q
        simp only [Pi.sub_apply]
        field_simp
        ring
      simp only [h]
      rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, integral_id]
      simp
      field_simp
      norm_num
    rw [this, ENNReal.toReal_ofReal (by positivity)]
  · intro q hq
    rw [le_sub_iff_add_le, ← add_div, div_le_one hy]
    linarith [hq.2]

/-- The three sectors with the angles of the triangle `0, 1, u` make up half a disc. -/
private theorem measureReal_sectors {u : ℂ} (hu : 0 < u.im) :
    volume.real (Metric.ball 0 1 ∩ {w : ℂ | w.im < 0 ∧ u.im * w.re - u.re * w.im < 0}) +
      volume.real (Metric.ball 1 1 ∩
        {w : ℂ | w.im < 0 ∧ (u.re - 1) * w.im - u.im * (w.re - 1) < 0}) +
      volume.real (Metric.ball u 1 ∩ {w : ℂ | u.im * w.re - u.re * w.im < 0 ∧
        (u.re - 1) * w.im - u.im * (w.re - 1) < 0}) = π / 2 := by
  classical
  have hS : ∀ f g : ℂ → ℝ, Measurable f → Measurable g →
      MeasurableSet {w | f w < 0 ∧ g w < 0} := fun f g hf hg ↦
    (measurableSet_lt hf measurable_const).inter (measurableSet_lt hg measurable_const)
  have h1 : volume.real (Metric.ball 0 1 ∩ {w : ℂ | w.im < 0 ∧ u.im * w.re - u.re * w.im < 0}) =
      volume.real (Metric.ball 0 1 ∩ {w : ℂ | -w.im < 0 ∧ -(u.im * w.re - u.re * w.im) < 0}) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℂ)).measureReal_preimage
      (measurableSet_ball.inter (hS _ _ (by fun_prop) (by fun_prop))).nullMeasurableSet]
    congr 1
    ext w
    simp only [mem_preimage, mem_inter_iff, mem_ball_one_iff, mem_ofPred_eq, Complex.neg_re,
      Complex.neg_im, Complex.zero_re, Complex.zero_im]
    ring_nf
  have h2 : volume.real (Metric.ball 1 1 ∩
        {w : ℂ | w.im < 0 ∧ (u.re - 1) * w.im - u.im * (w.re - 1) < 0}) =
      volume.real (Metric.ball 0 1 ∩
        {w : ℂ | -w.im < 0 ∧ -((u.re - 1) * w.im - u.im * w.re) < 0}) := by
    rw [← (Measure.measurePreserving_sub_left (volume : Measure ℂ) 1).measureReal_preimage
      (measurableSet_ball.inter (hS _ _ (by fun_prop) (by fun_prop))).nullMeasurableSet]
    congr 1
    ext w
    simp only [mem_preimage, mem_inter_iff, mem_ball_one_iff, mem_ofPred_eq, Complex.sub_re,
      Complex.sub_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im]
    ring_nf
  have h3 : volume.real (Metric.ball u 1 ∩ {w : ℂ | u.im * w.re - u.re * w.im < 0 ∧
        (u.re - 1) * w.im - u.im * (w.re - 1) < 0}) =
      volume.real (Metric.ball 0 1 ∩ {w : ℂ | u.im * w.re - u.re * w.im < 0 ∧
        (u.re - 1) * w.im - u.im * w.re < 0}) := by
    rw [← (measurePreserving_add_left (volume : Measure ℂ) u).measureReal_preimage
      (measurableSet_ball.inter (hS _ _ (by fun_prop) (by fun_prop))).nullMeasurableSet]
    congr 1
    ext w
    simp only [mem_preimage, mem_inter_iff, mem_ball_one_iff, mem_ofPred_eq, Complex.add_re,
      Complex.add_im, Complex.zero_re, Complex.zero_im]
    ring_nf
  have h4 : volume.real (Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | -w.im < 0}) = π / 2 := by
    have h := volume_real_half 0 0 (f := fun w ↦ -w.im) (by fun_prop) (by simp)
      (by simpa using volume_line 0 (Or.inr (neg_ne_zero.2 one_ne_zero)) (a := 0))
    rw [union_self, dist_self, commonArea, zero_div, arccos_zero] at h
    rw [h]
    ring
  have hfin : ∀ s : Set ℂ, volume (Metric.ball (0 : ℂ) 1 ∩ s) ≠ ⊤ := fun s ↦
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hm : ∀ f g : ℂ → ℝ, Measurable f → Measurable g →
      MeasurableSet (Metric.ball (0 : ℂ) 1 ∩ {w | f w < 0 ∧ g w < 0}) := fun f g hf hg ↦
    measurableSet_ball.inter (hS f g hf hg)
  have key := sum_measureReal_congr
    (s := ![Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | -w.im < 0 ∧ -(u.im * w.re - u.re * w.im) < 0},
      Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | -w.im < 0 ∧ -((u.re - 1) * w.im - u.im * w.re) < 0},
      Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | u.im * w.re - u.re * w.im < 0 ∧
        (u.re - 1) * w.im - u.im * w.re < 0}])
    (t := ![Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | -w.im < 0}])
    (by
      simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.forall_iff, and_true]
      exact ⟨hm _ _ (by fun_prop) (by fun_prop), hm _ _ (by fun_prop) (by fun_prop),
        hm _ _ (by fun_prop) (by fun_prop)⟩)
    (by
      simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, IsEmpty.forall_iff, and_true]
      exact measurableSet_ball.inter (measurableSet_lt (by fun_prop) measurable_const))
    (by
      simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.forall_iff, and_true]
      exact ⟨hfin _, hfin _, hfin _⟩)
    (by
      simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, IsEmpty.forall_iff, and_true]
      exact hfin _)
    (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_line (a := u.im) (b := -u.re) 0
          (Or.inl hu.ne')), measure_eq_zero_iff_ae_notMem.1 (volume_line (a := -u.im)
          (b := u.re - 1) 0 (Or.inl (neg_ne_zero.2 hu.ne')))] with w h₁ h₂
      have h₁' : u.im * w.re - u.re * w.im ≠ 0 := fun h ↦ h₁ (by linarith)
      have h₂' : (u.re - 1) * w.im - u.im * w.re ≠ 0 := fun h ↦ h₂ (by linarith)
      have h₃ : w.im + (u.im * w.re - u.re * w.im) + ((u.re - 1) * w.im - u.im * w.re) = 0 := by
        ring
      simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, indicator_apply,
        mem_inter_iff, mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        Pi.one_apply]
      generalize u.im * w.re - u.re * w.im = b at h₁' h₃
      generalize (u.re - 1) * w.im - u.im * w.re = c at h₂' h₃
      by_cases hw : w ∈ Metric.ball (0 : ℂ) 1
      · rcases lt_or_gt_of_ne h₁' with hb | hb <;> rcases lt_or_gt_of_ne h₂' with hc | hc <;>
          rcases lt_or_ge 0 w.im with ha | ha <;>
          first
          | (exfalso; linarith)
          | simp [hw, ha, hb, hc, ha.not_gt, hb.not_gt, hc.not_gt]
      · simp [hw])
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero] at key
  rw [h1, h2, h3, ← h4]
  linarith

/-- The indicator functions of three discs `A`, `B`, `C` and of the half planes bounded by the sides
of a triangle: away from the sides, each point is counted equally often on both sides. -/
private theorem sum_indicator_triangle {A B C : Set ℂ} {f g h : ℂ → ℝ} {w : ℂ} (hf : f w ≠ 0)
    (hg : g w ≠ 0) (hh : h w ≠ 0)
    (h0 : 0 < f w → 0 < g w → 0 < h w → w ∈ A) (h1 : f w < 0 → w ∈ C → w ∈ A ∨ w ∈ B)
    (h2 : g w < 0 → 0 < h w → w ∈ B → w ∈ A ∨ w ∈ C)
    (h3 : h w < 0 → 0 < g w → w ∈ A → w ∈ B ∨ w ∈ C)
    (h4 : g w < 0 → h w < 0 → w ∈ A → w ∈ B → w ∈ C) (h5 : f w < 0 → g w < 0 → w ∉ B)
    (h6 : f w < 0 → h w < 0 → w ∉ A) :
    ∑ i, ((![A ∩ B ∩ C, A, B, C, A ∩ {w | f w < 0 ∧ g w < 0}, B ∩ {w | f w < 0 ∧ h w < 0},
        C ∩ {w | g w < 0 ∧ h w < 0}] : Fin 7 → Set ℂ) i).indicator (1 : ℂ → ℝ) w =
      ∑ i, ((![{w | 0 < f w ∧ 0 < g w ∧ 0 < h w}, (A ∪ B) ∩ {w | f w < 0}, (A ∪ C) ∩ {w | g w < 0},
        (B ∪ C) ∩ {w | h w < 0}, A ∩ B, A ∩ C, B ∩ C] : Fin 7 → Set ℂ) i).indicator
          (1 : ℂ → ℝ) w := by
  classical
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, indicator_apply,
    mem_inter_iff, mem_union, mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Pi.one_apply]
  rcases lt_or_gt_of_ne hf with ha | ha <;> rcases lt_or_gt_of_ne hg with hb | hb <;>
    rcases lt_or_gt_of_ne hh with hc | hc <;>
    simp only [ha, hb, hc, ha.not_gt, hb.not_gt, hc.not_gt, true_imp_iff, false_imp_iff] at * <;>
    by_cases hA : w ∈ A <;> by_cases hB : w ∈ B <;> by_cases hC : w ∈ C <;>
    simp [hA, hB, hC] at *

/-- A point that is in the discs around `0` and `1`, but not in the disc around `(1 - √3 i) / 2`, is
in the upper half plane. -/
theorem im_pos_of_mem_ball {u : ℂ} (h0 : u ∈ Metric.ball 0 1) (h1 : u ∈ Metric.ball 1 1)
    (hz : 0 ≤ u.re ^ 2 - u.re + u.im ^ 2 + √3 * u.im) : 0 < u.im := by
  rw [mem_ball_one_iff] at h0 h1
  simp only [Complex.zero_re, Complex.zero_im, sub_zero, Complex.one_re, Complex.one_im] at h0 h1
  by_contra! h
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h4 : 1 < √3 := lt_sqrt_of_sq_lt (by norm_num)
  have h5 : -1 < u.im := by nlinarith
  have h6 : 0 < u.re := by nlinarith
  have h7 : u.re < 1 := by nlinarith
  nlinarith [mul_pos h6 (sub_pos.2 h7),
    mul_nonneg (neg_nonneg.2 h) (show 0 ≤ √3 + u.im by linarith)]

/-- **The area common to three unit discs** around `0`, `1` and a point `u` that is in the discs
around `0` and `1`, but not in the disc around `(1 - √3 i) / 2`: half the sum of the areas common to
two of the discs, less `π / 2`, plus the area of the triangle `0, 1, u`. -/
theorem measureReal_ball_inter_ball_inter_ball {u : ℂ}
    (h0 : u ∈ Metric.ball 0 1) (h1 : u ∈ Metric.ball 1 1)
    (hz : 0 ≤ u.re ^ 2 - u.re + u.im ^ 2 + √3 * u.im) :
    volume.real (Metric.ball 0 1 ∩ Metric.ball 1 1 ∩ Metric.ball u 1) =
      (commonArea 1 + commonArea ‖u‖ + commonArea ‖u - 1‖ - π) / 2 + u.im / 2 := by
  classical
  have hu := im_pos_of_mem_ball h0 h1 hz
  rw [mem_ball_one_iff] at h0 h1
  simp only [Complex.zero_re, Complex.zero_im, sub_zero, Complex.one_re, Complex.one_im] at h0 h1
  have m1 : Measurable fun w : ℂ ↦ w.im := by fun_prop
  have m2 : Measurable fun w : ℂ ↦ u.im * w.re - u.re * w.im := by fun_prop
  have m3 : Measurable fun w : ℂ ↦ (u.re - 1) * w.im - u.im * (w.re - 1) := by fun_prop
  have n1 := volume_line (a := 0) (b := 1) 0 (Or.inr one_ne_zero)
  have n2 := volume_line (a := u.im) (b := -u.re) 0 (Or.inl hu.ne')
  have n3 := volume_line (a := -u.im) (b := u.re - 1) (-u.im) (Or.inl (neg_ne_zero.2 hu.ne'))
  have e1 := volume_real_half 0 1 m1 (by simp) (by simpa using n1)
  have e2 := volume_real_half 0 u m2 (fun w ↦ by simp; ring) (by
    rw [← n2]
    congr 1
    ext w
    simp only [mem_ofPred_eq]
    rw [neg_mul, ← sub_eq_add_neg])
  have e3 := volume_real_half 1 u m3 (fun w ↦ by simp; ring) (by
    rw [← n3]
    congr 1
    ext w
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith)
  have e4 := measureReal_sectors hu
  have e5 := measureReal_triangle (x := u.re) hu
  have mA := measurableSet_ball (x := (0 : ℂ)) (ε := 1)
  have mB := measurableSet_ball (x := (1 : ℂ)) (ε := 1)
  have mC := measurableSet_ball (x := u) (ε := 1)
  have fA := measure_ball_lt_top (μ := volume) (x := (0 : ℂ)) (r := 1)
  have fB := measure_ball_lt_top (μ := volume) (x := (1 : ℂ)) (r := 1)
  have fC := measure_ball_lt_top (μ := volume) (x := u) (r := 1)
  have neg : ∀ {f : ℂ → ℝ}, Measurable f → MeasurableSet {w | f w < 0} := fun hf ↦
    measurableSet_lt hf measurable_const
  have pos : ∀ {f : ℂ → ℝ}, Measurable f → MeasurableSet {w | 0 < f w} := fun hf ↦
    measurableSet_lt measurable_const hf
  have fin : ∀ {s t : Set ℂ}, volume s < ⊤ → volume (s ∩ t) ≠ ⊤ := fun h ↦
    ((measure_mono inter_subset_left).trans_lt h).ne
  have fU : ∀ {s t : Set ℂ}, volume s < ⊤ → volume t < ⊤ → volume (s ∪ t) < ⊤ := fun h h' ↦
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨h, h'⟩)
  have ftri : volume {w : ℂ | 0 < w.im ∧ 0 < u.im * w.re - u.re * w.im ∧
      0 < (u.re - 1) * w.im - u.im * (w.re - 1)} ≠ ⊤ := by
    intro h
    rw [measureReal_def, h] at e5
    simp at e5
    linarith
  have key := sum_measureReal_congr
    (s := ![Metric.ball 0 1 ∩ Metric.ball 1 1 ∩ Metric.ball u 1, Metric.ball 0 1, Metric.ball 1 1,
      Metric.ball u 1, Metric.ball 0 1 ∩ {w : ℂ | w.im < 0 ∧ u.im * w.re - u.re * w.im < 0},
      Metric.ball 1 1 ∩ {w : ℂ | w.im < 0 ∧ (u.re - 1) * w.im - u.im * (w.re - 1) < 0},
      Metric.ball u 1 ∩ {w : ℂ | u.im * w.re - u.re * w.im < 0 ∧
        (u.re - 1) * w.im - u.im * (w.re - 1) < 0}])
    (t := ![{w : ℂ | 0 < w.im ∧ 0 < u.im * w.re - u.re * w.im ∧
        0 < (u.re - 1) * w.im - u.im * (w.re - 1)},
      (Metric.ball 0 1 ∪ Metric.ball 1 1) ∩ {w : ℂ | w.im < 0},
      (Metric.ball 0 1 ∪ Metric.ball u 1) ∩ {w : ℂ | u.im * w.re - u.re * w.im < 0},
      (Metric.ball 1 1 ∪ Metric.ball u 1) ∩ {w : ℂ | (u.re - 1) * w.im - u.im * (w.re - 1) < 0},
      Metric.ball 0 1 ∩ Metric.ball 1 1, Metric.ball 0 1 ∩ Metric.ball u 1,
      Metric.ball 1 1 ∩ Metric.ball u 1])
    (by
      simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.forall_iff, and_true]
      exact ⟨(mA.inter mB).inter mC, mA, mB, mC, mA.inter ((neg m1).inter (neg m2)),
        mB.inter ((neg m1).inter (neg m3)), mC.inter ((neg m2).inter (neg m3))⟩)
    (by
      simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.forall_iff, and_true]
      exact ⟨(pos m1).inter ((pos m2).inter (pos m3)), (mA.union mB).inter (neg m1),
        (mA.union mC).inter (neg m2), (mB.union mC).inter (neg m3), mA.inter mB, mA.inter mC,
        mB.inter mC⟩)
    (by
      simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.forall_iff, and_true]
      exact ⟨fin (fin fA).lt_top, fA.ne, fB.ne, fC.ne, fin fA, fin fB, fin fC⟩)
    (by
      simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.forall_iff, and_true]
      exact ⟨ftri, fin (fU fA fB), fin (fU fA fC), fin (fU fB fC), fin fA, fin fA, fin fB⟩)
    (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 n1, measure_eq_zero_iff_ae_notMem.1 n2,
        measure_eq_zero_iff_ae_notMem.1 n3] with w h₁ h₂ h₃
      have h₁' : w.im ≠ 0 := fun h ↦ h₁ (by linarith)
      have h₂' : u.im * w.re - u.re * w.im ≠ 0 := fun h ↦ h₂ (by linarith)
      have h₃' : (u.re - 1) * w.im - u.im * (w.re - 1) ≠ 0 := fun h ↦ h₃ (by linarith)
      have t0 := mem_disc_of_mem_triangle (p := w.re) (q := w.im) hu h0 h1
      have t1 := edge_zero_one (p := w.re) (q := w.im) hu h0 h1 hz
      have t2 := edge_zero_vertex (p := w.re) (q := w.im) hu h0 h1
      have t3 := edge_zero_vertex (x := 1 - u.re) (y := u.im) (p := 1 - w.re) (q := w.im) hu
        (by linarith) (by linarith)
      have t4 := sector_vertex (x := u.re) (y := u.im) (p := w.re) (q := w.im)
      have hx0 : 0 < u.re := by nlinarith
      have hx1 : u.re < 1 := by nlinarith
      have t5 : w.im < 0 → u.im * w.re - u.re * w.im < 0 → 1 ≤ (w.re - 1) ^ 2 + w.im ^ 2 := by
        intro h h'
        have : w.re < 0 := by nlinarith [mul_pos hx0 (neg_pos.2 h)]
        nlinarith
      have t6 : w.im < 0 → (u.re - 1) * w.im - u.im * (w.re - 1) < 0 →
          1 ≤ w.re ^ 2 + w.im ^ 2 := by
        intro h h'
        have : 1 < w.re := by nlinarith [mul_pos (sub_pos.2 hx1) (neg_pos.2 h)]
        nlinarith
      rw [show u.im * (1 - w.re) - (1 - u.re) * w.im =
          (u.re - 1) * w.im - u.im * (w.re - 1) by ring,
        show (1 - u.re - 1) * w.im - u.im * (1 - w.re - 1) = u.im * w.re - u.re * w.im by ring,
        show (1 - w.re) ^ 2 = (w.re - 1) ^ 2 by ring,
        show (1 - w.re - (1 - u.re)) ^ 2 = (w.re - u.re) ^ 2 by ring,
        show (1 - w.re - 1) ^ 2 = w.re ^ 2 by ring] at t3
      refine sum_indicator_triangle (A := Metric.ball 0 1) (B := Metric.ball 1 1)
        (C := Metric.ball u 1) h₁' h₂' h₃' ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [mem_ball_one_iff, Complex.zero_re, Complex.zero_im, Complex.one_re,
          Complex.one_im, sub_zero]
      · exact t0
      · exact fun h h' ↦ by contrapose! h'; exact t1 h h'.1 h'.2
      · exact fun h h' h'' ↦ by contrapose! h''; exact t2 h h' h''.1 h''.2
      · exact fun h h' h'' ↦ by contrapose! h''; exact t3 h h' h''.1 h''.2
      · exact fun h h' ↦ t4 h h' hu
      · exact fun h h' ↦ not_lt.2 (t5 h h')
      · exact fun h h' ↦ not_lt.2 (t6 h h'))
  simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, measureReal_ball_one, measureReal_ball_inter_ball] at key
  rw [e1, e2, e3, e5] at key
  have d1 : dist (0 : ℂ) 1 = 1 := by simp
  have d2 : dist (0 : ℂ) u = ‖u‖ := by simp
  have d3 : dist (1 : ℂ) u = ‖u - 1‖ := by rw [dist_comm, dist_eq_norm]
  rw [d1, d2, d3] at key
  linarith

end DiscIntersection
