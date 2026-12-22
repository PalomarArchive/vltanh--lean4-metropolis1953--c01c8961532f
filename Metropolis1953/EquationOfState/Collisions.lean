module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Section III A: the mean force on a particle

The collisions of the spheres are represented by those of a particle of radius `d₀` with point
particles of the density `n` around it (p. 9). -/

@[expose] public section

namespace Metropolis1953

open MeasureTheory

/-- **Elastic recoil** (`eq:8`), p. 9: a point particle of mass `m` that recoils elastically from a
particle that stays at rest, along the unit radius vector `e`, gives it the impulse `2 m v cos φ`,
twice the component of its momentum along `e`. -/
theorem elastic_recoil {m J : ℝ} (hm : 0 < m) (hJ : J ≠ 0) {e v v' : Fin 2 → ℝ}
    (he : ∑ c, e c ^ 2 = 1)
    (hv : ∀ c, m * v' c = m * v c - J * e c) (hel : ∑ c, v' c ^ 2 = ∑ c, v c ^ 2) :
    J = 2 * m * ∑ c, v c * e c := by
  have hv' : ∀ c, v' c = v c - J / m * e c := fun c ↦ by
    have := hv c
    field_simp
    linear_combination this
  have hsq : ∑ c, v' c ^ 2 = ∑ c, v c ^ 2 - 2 * (J / m) * ∑ c, v c * e c + (J / m) ^ 2 := by
    rw [← mul_one ((J / m) ^ 2), ← he]
    simp only [hv', Fin.sum_univ_two]
    ring
  have hJm : J / m ≠ 0 := div_ne_zero hJ hm.ne'
  have h : J / m = 2 * ∑ c, v c * e c :=
    mul_left_cancel₀ hJm (by linear_combination hel - hsq)
  rw [div_eq_iff hm.ne'] at h
  linear_combination h

/-- In an elastic collision of two particles of the same mass `m` the impulse is `m` times the
component of the relative velocity along the line of centres (`eq:8`). -/
theorem elastic_collision {m J : ℝ} (hm : 0 < m) (hJ : J ≠ 0) {e v v' w w' : Fin 2 → ℝ}
    (he : ∑ c, e c ^ 2 = 1) (hv : ∀ c, m * v' c = m * v c - J * e c)
    (hw : ∀ c, m * w' c = m * w c + J * e c)
    (hel : ∑ c, v' c ^ 2 + ∑ c, w' c ^ 2 = ∑ c, v c ^ 2 + ∑ c, w c ^ 2) :
    J = m * ∑ c, (v c - w c) * e c := by
  have hv' : ∀ c, v' c = v c - J / m * e c := fun c ↦ by
    have := hv c
    field_simp
    linear_combination this
  have hw' : ∀ c, w' c = w c + J / m * e c := fun c ↦ by
    have := hw c
    field_simp
    linear_combination this
  have hsq : ∑ c, v' c ^ 2 + ∑ c, w' c ^ 2 = ∑ c, v c ^ 2 + ∑ c, w c ^ 2 -
      2 * (J / m) * ∑ c, (v c - w c) * e c + 2 * (J / m) ^ 2 := by
    rw [← mul_one ((J / m) ^ 2), ← he]
    simp only [hv', hw', Fin.sum_univ_two]
    ring
  have hJm : J / m ≠ 0 := div_ne_zero hJ hm.ne'
  have h : J / m = ∑ c, (v c - w c) * e c :=
    mul_left_cancel₀ hJm (by linear_combination (hel - hsq) / 2)
  rw [div_eq_iff hm.ne'] at h
  linear_combination h

/-- **The particles that collide** (`eq:8`), p. 9. A particle with the velocity `(v, 0)` strikes the
surface of a disc of radius `d₀` around the origin at the point `d₀ (-cos φ, sin φ)`, where `φ` is
the angle between its velocity and the radius. The particles that collide in the time `Δt` with an
angle between `φ₁` and `φ₂` are in an area `∫ d₀ v cos φ Δt dφ`. This is the area
`2 π d₀ v cos φ Δt` of the paper, for equally probable angles with the density `dφ / 2 π`. -/
theorem collision_area {d₀ v Δt φ₁ φ₂ : ℝ} (hd : 0 < d₀) (hv : 0 < v) (hΔ : 0 ≤ Δt)
    (h₁ : -(Real.pi / 2) ≤ φ₁) (h : φ₁ ≤ φ₂) (h₂ : φ₂ ≤ Real.pi / 2) :
    volume.real {x : Fin 2 → ℝ | ∃ t ∈ Set.Ioc 0 Δt, ∃ φ ∈ Set.Ioc φ₁ φ₂,
        x 0 + v * t = -(d₀ * Real.cos φ) ∧ x 1 = d₀ * Real.sin φ} =
      ∫ φ in φ₁..φ₂, d₀ * v * Real.cos φ * Δt := by
  set T : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Ioc (d₀ * Real.sin φ₁) (d₀ * Real.sin φ₂) ∧
    p.1 ∈ Set.Ico (-√(d₀ ^ 2 - p.2 ^ 2) - v * Δt) (-√(d₀ ^ 2 - p.2 ^ 2))} with hT
  have hTm : MeasurableSet T := by
    have hf : Measurable fun p : ℝ × ℝ ↦ -√(d₀ ^ 2 - p.2 ^ 2) := by fun_prop
    exact (measurable_snd measurableSet_Ioc).inter
      ((measurableSet_le (hf.sub_const (v * Δt)) measurable_fst).inter
        (measurableSet_lt measurable_fst hf))
  have hcos : ∀ φ ∈ Set.Icc φ₁ φ₂, √(d₀ ^ 2 - (d₀ * Real.sin φ) ^ 2) = d₀ * Real.cos φ := by
    intro φ hφ
    rw [show d₀ ^ 2 - (d₀ * Real.sin φ) ^ 2 = (d₀ * Real.cos φ) ^ 2 by
      linear_combination -(d₀ ^ 2) * Real.sin_sq_add_cos_sq φ]
    exact Real.sqrt_sq (mul_nonneg hd.le
      (Real.cos_nonneg_of_mem_Icc ⟨h₁.trans hφ.1, hφ.2.trans h₂⟩))
  have hmono : ∀ {a b : ℝ}, a ∈ Set.Icc φ₁ φ₂ → b ∈ Set.Icc φ₁ φ₂ →
      (d₀ * Real.sin a ≤ d₀ * Real.sin b ↔ a ≤ b) := fun {a b} ha hb ↦ by
    rw [mul_le_mul_iff_of_pos_left hd]
    exact Real.strictMonoOn_sin.le_iff_le ⟨h₁.trans ha.1, ha.2.trans h₂⟩
      ⟨h₁.trans hb.1, hb.2.trans h₂⟩
  have hset : {x : Fin 2 → ℝ | ∃ t ∈ Set.Ioc 0 Δt, ∃ φ ∈ Set.Ioc φ₁ φ₂,
      x 0 + v * t = -(d₀ * Real.cos φ) ∧ x 1 = d₀ * Real.sin φ} =
      MeasurableEquiv.finTwoArrow ⁻¹' T := by
    ext x
    change _ ↔ x 1 ∈ Set.Ioc (d₀ * Real.sin φ₁) (d₀ * Real.sin φ₂) ∧
      x 0 ∈ Set.Ico (-√(d₀ ^ 2 - x 1 ^ 2) - v * Δt) (-√(d₀ ^ 2 - x 1 ^ 2))
    constructor
    · rintro ⟨t, ht, φ, hφ, hx0, hx1⟩
      have hφ' : φ ∈ Set.Icc φ₁ φ₂ := Set.Ioc_subset_Icc_self hφ
      rw [hx1, hcos φ hφ']
      refine ⟨⟨?_, (hmono hφ' (Set.right_mem_Icc.2 h)).2 hφ.2⟩, ?_, ?_⟩
      · exact lt_of_not_ge fun h' ↦ hφ.1.not_ge ((hmono hφ' (Set.left_mem_Icc.2 h)).1 h')
      · nlinarith [mul_le_mul_of_nonneg_left ht.2 hv.le]
      · nlinarith [mul_pos hv ht.1]
    · rintro ⟨hx1, hx0⟩
      obtain ⟨φ, hφ, hφx⟩ : x 1 ∈ (fun φ ↦ d₀ * Real.sin φ) '' Set.Icc φ₁ φ₂ :=
        intermediate_value_Icc h (by fun_prop) (Set.Ioc_subset_Icc_self hx1)
      have hφx : d₀ * Real.sin φ = x 1 := hφx
      rw [← hφx, hcos φ hφ] at hx0
      refine ⟨(-(d₀ * Real.cos φ) - x 0) / v, ⟨div_pos (by linarith [hx0.2]) hv, ?_⟩, φ,
        ⟨lt_of_not_ge fun h' ↦ ?_, hφ.2⟩, ?_, hφx.symm⟩
      · rw [div_le_iff₀ hv]
        linarith [hx0.1]
      · rw [← hφx] at hx1
        exact hx1.1.not_ge ((hmono hφ (Set.left_mem_Icc.2 h)).2 h')
      · field_simp
        ring
  have hslice : ∀ y, volume ((fun x ↦ (x, y)) ⁻¹' T) =
      (Set.Ioc (d₀ * Real.sin φ₁) (d₀ * Real.sin φ₂)).indicator
        (fun _ ↦ ENNReal.ofReal (v * Δt)) y := fun y ↦ by
    by_cases hy : y ∈ Set.Ioc (d₀ * Real.sin φ₁) (d₀ * Real.sin φ₂)
    · have : (fun x ↦ (x, y)) ⁻¹' T =
          Set.Ico (-√(d₀ ^ 2 - y ^ 2) - v * Δt) (-√(d₀ ^ 2 - y ^ 2)) := by
        ext x
        exact and_iff_right hy
      rw [this, Real.volume_Ico, Set.indicator_of_mem hy]
      congr 1
      ring
    · have : (fun x ↦ (x, y)) ⁻¹' T = ∅ := by
        ext x
        exact iff_of_false (fun h' ↦ hy h'.1) (Set.notMem_empty x)
      rw [this, measure_empty, Set.indicator_of_notMem hy]
  have hsin : 0 ≤ d₀ * Real.sin φ₂ - d₀ * Real.sin φ₁ :=
    sub_nonneg.2 ((hmono (Set.left_mem_Icc.2 h) (Set.right_mem_Icc.2 h)).2 h)
  rw [hset, measureReal_def, (volume_preserving_finTwoArrow ℝ).measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_apply_symm hTm]
  simp only [hslice]
  rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (mul_nonneg hv.le hΔ), ENNReal.toReal_ofReal (by positivity)]
  simp only [mul_right_comm _ (Real.cos _) Δt]
  rw [intervalIntegral.integral_const_mul, integral_cos]
  ring

/-- **Equation (8)** (`eq:8`), pp. 9 and 10, for one speed `v`: in the time `Δt` the particles in an
area `2 π d₀ v cos φ Δt` collide (`collision_area`), each with the average force `2 m v cos φ / Δt`.
All angles `φ` in `(-π, π)` are equally probable, and those with `|φ| < π / 2` give collisions. The
mean force is `m v² π d₀ n`. -/
theorem equation8 (m v d₀ n : ℝ) {Δt : ℝ} (hΔ : Δt ≠ 0) :
    1 / (2 * Real.pi) * ∫ φ in (-(Real.pi / 2))..(Real.pi / 2),
        n * (2 * Real.pi * d₀ * v * Real.cos φ * Δt) * (2 * m * v * Real.cos φ / Δt) =
      m * v ^ 2 * Real.pi * d₀ * n := by
  have h : ∀ φ, n * (2 * Real.pi * d₀ * v * Real.cos φ * Δt) * (2 * m * v * Real.cos φ / Δt) =
      4 * Real.pi * d₀ * m * v ^ 2 * n * Real.cos φ ^ 2 := fun φ ↦ by
    field_simp
    ring
  simp only [h]
  rw [intervalIntegral.integral_const_mul, integral_cos_sq]
  simp only [Real.cos_neg, Real.cos_pi_div_two]
  field_simp
  ring

/-- The component of the velocity `v` along the unit vector with the angle `θ`, if it is positive.
-/
noncomputable def approach (v : Fin 2 → ℝ) (θ : ℝ) : ℝ :=
  max 0 (v 0 * Real.cos θ + v 1 * Real.sin θ)

/-- The mean of `(v · e_θ)₊²` over a full turn is a quarter of `|v|²`: in the direction opposite to
`e_θ` the positive part is the negative part of `v · e_θ`, so the integral over the full turn is
that of `(v · e_θ)²` over a half turn. -/
theorem integral_approach_sq (v : Fin 2 → ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), approach v θ ^ 2 = Real.pi / 2 * ∑ c, v c ^ 2 := by
  have hc : Continuous fun θ ↦ approach v θ ^ 2 := by
    unfold approach
    fun_prop
  have hturn : ∫ θ in Real.pi..(2 * Real.pi), approach v θ ^ 2 =
      ∫ θ in (0 : ℝ)..Real.pi, approach v (θ + Real.pi) ^ 2 := by
    rw [intervalIntegral.integral_comp_add_right (fun θ ↦ approach v θ ^ 2), zero_add, ← two_mul]
  have hsq : ∀ θ, approach v θ ^ 2 + approach v (θ + Real.pi) ^ 2 =
      v 0 ^ 2 * Real.cos θ ^ 2 + 2 * v 0 * v 1 * (Real.sin θ * Real.cos θ) +
        v 1 ^ 2 * Real.sin θ ^ 2 := fun θ ↦ by
    simp only [approach, Real.cos_add_pi, Real.sin_add_pi]
    rcases le_total 0 (v 0 * Real.cos θ + v 1 * Real.sin θ) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  have hc' : Continuous fun θ ↦ approach v (θ + Real.pi) ^ 2 :=
    hc.comp (continuous_add_const Real.pi)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 Real.pi)
    (hc.intervalIntegrable Real.pi _), hturn, ← intervalIntegral.integral_add
    (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _)]
  simp only [hsq]
  rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq,
    integral_sin_mul_cos₁, Real.sin_pi, Real.sin_zero, Fin.sum_univ_two]
  ring

/-- **Equation (8), averaged over the velocities** (`eq:8`), p. 10: for the velocity distribution
`μ` of the point particles, the mean force is `m π d₀ n` times the mean square of the velocity. `θ`
is the angle of the direction from a point of the surface of the central particle to its centre, so
that `approach v θ` is `v cos φ` when it is positive. -/
theorem equation8_mean (m d₀ n : ℝ) (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] :
    ∫ v, (∫ θ in (0 : ℝ)..(2 * Real.pi), n * d₀ * approach v θ * (2 * m * approach v θ)) ∂μ =
      m * (∫ v, ∑ c, v c ^ 2 ∂μ) * Real.pi * d₀ * n := by
  have h : ∀ v : Fin 2 → ℝ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), n * d₀ * approach v θ * (2 * m * approach v θ) =
        m * Real.pi * d₀ * n * ∑ c, v c ^ 2 := fun v ↦ by
    have h1 : ∀ θ, n * d₀ * approach v θ * (2 * m * approach v θ) =
        2 * m * n * d₀ * approach v θ ^ 2 := fun θ ↦ by ring
    simp only [h1]
    rw [intervalIntegral.integral_const_mul, integral_approach_sq]
    ring
  simp only [h]
  rw [integral_const_mul]
  ring

/-- **The central particle moves too** (`eq:8`), p. 9. In the paper's representation of the
collisions the central particle is at rest: `v cos φ` gives the rate and `2 m v cos φ` the impulse.
If both particles of a collision have velocities with the distribution `μ`, independent and with the
mean zero, the relative velocity decides the rate of the collisions and the impulse, and the mean
force is the same. -/
theorem equation8_moving (m d₀ n : ℝ) (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ c, Integrable (fun v ↦ v c ^ 2) μ) (h0 : ∀ c, ∫ v, v c ∂μ = 0) :
    ∫ w, ∫ v, (∫ θ in (0 : ℝ)..(2 * Real.pi),
        n * d₀ * approach (v - w) θ * (m * approach (v - w) θ)) ∂μ ∂μ =
      m * (∫ v, ∑ c, v c ^ 2 ∂μ) * Real.pi * d₀ * n := by
  have h : ∀ v w : Fin 2 → ℝ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), n * d₀ * approach (v - w) θ * (m * approach (v - w) θ) =
        m * Real.pi * d₀ * n / 2 * ∑ c, (v c - w c) ^ 2 := fun v w ↦ by
    have h1 : ∀ θ, n * d₀ * approach (v - w) θ * (m * approach (v - w) θ) =
        m * n * d₀ * approach (v - w) θ ^ 2 := fun θ ↦ by ring
    simp only [h1]
    rw [intervalIntegral.integral_const_mul, integral_approach_sq]
    simp only [Pi.sub_apply]
    ring
  -- the mean of `|v - w|²` over `v`, since the mean of `v` is zero
  have h2 : ∀ w : Fin 2 → ℝ, ∫ v, ∑ c, (v c - w c) ^ 2 ∂μ =
      ∑ c, ((∫ v, v c ^ 2 ∂μ) + w c ^ 2) := fun w ↦ by
    have hi : ∀ c, Integrable (fun v : Fin 2 → ℝ ↦ v c) μ := fun c ↦
      ((memLp_two_iff_integrable_sq (measurable_pi_apply c).aestronglyMeasurable).2
        (hμ c)).integrable one_le_two
    have h3 : ∀ c, Integrable (fun v : Fin 2 → ℝ ↦ v c ^ 2 - 2 * w c * v c) μ := fun c ↦
      (hμ c).sub ((hi c).const_mul _)
    have h4 : ∀ c, Integrable (fun v : Fin 2 → ℝ ↦ v c ^ 2 - 2 * w c * v c + w c ^ 2) μ := fun c ↦
      (h3 c).add (integrable_const _)
    have h5 : ∀ (v : Fin 2 → ℝ) (c : Fin 2),
        (v c - w c) ^ 2 = v c ^ 2 - 2 * w c * v c + w c ^ 2 := fun v c ↦ by ring
    simp only [h5]
    rw [integral_finsetSum _ fun c _ ↦ h4 c]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_add (h3 c) (integrable_const _),
      integral_sub (hμ c) ((hi c).const_mul _), integral_const_mul, h0, integral_const]
    simp
  have h6 : ∀ c, Integrable (fun w : Fin 2 → ℝ ↦ (∫ v, v c ^ 2 ∂μ) + w c ^ 2) μ := fun c ↦
    (integrable_const _).add (hμ c)
  have h7 : ∀ c, ∫ w, ((∫ v, v c ^ 2 ∂μ) + w c ^ 2) ∂μ = 2 * ∫ v, v c ^ 2 ∂μ := fun c ↦ by
    rw [integral_add (integrable_const _) (hμ c), integral_const]
    simp [two_mul]
  simp only [h, integral_const_mul, h2]
  rw [integral_finsetSum _ fun c _ ↦ h6 c, integral_finsetSum _ fun c _ ↦ hμ c]
  simp only [h7, ← Finset.mul_sum]
  ring

/-- **Equation (9)** (`eq:9`), p. 10: with the mean force (8) on each of the `N` particles, the sum
`1/2 ∑_i ∑_j r_ij F_ij` with `r_ij = d₀` is `(N m v² / 2) π d₀² n`. The paper has a minus sign on
both sides, because the signs of its forces are reversed. -/
theorem equation9 {N : ℕ} (F : Fin N → Fin N → ℝ) (m v2 d₀ n : ℝ)
    (h8 : ∀ i, ∑ j with j ≠ i, F i j = m * v2 * Real.pi * d₀ * n) :
    1 / 2 * ∑ i, ∑ j with j ≠ i, d₀ * F i j = N * m * v2 / 2 * (Real.pi * d₀ ^ 2 * n) := by
  simp only [← Finset.mul_sum, h8, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

end Metropolis1953
