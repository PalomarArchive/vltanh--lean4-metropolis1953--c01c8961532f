module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Section III A: the mean force on a particle

The collisions of the spheres are represented by those of a particle of radius `d₀` with point particles
of the density `n` around it (p. 9). -/

@[expose] public section

namespace Metropolis1953

open MeasureTheory

/-- **Elastic recoil** (`eq:8`), p. 9: a point particle of mass `m` that recoils elastically from a
particle at rest, along the unit radius vector `e`, gives it the impulse `2 m v cos φ`, twice the
component of its momentum along `e`. -/
theorem elastic_recoil {m J : ℝ} (hm : 0 < m) (hJ : J ≠ 0) {e v v' : Fin 2 → ℝ} (he : ∑ c, e c ^ 2 = 1)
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

/-- In an elastic collision of two particles of the same mass `m` the impulse is `m` times the component
of the relative velocity along the line of centres (`eq:8`). -/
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

/-- **Equation (8)** (`eq:8`), pp. 9 and 10, for one speed `v`: in the time `Δt` the particles in an area
`2 π d₀ v cos φ Δt` collide, each with the average force `2 m v cos φ / Δt`. All angles `φ` in
`(-π, π)` are equally probable, and those with `|φ| < π / 2` give collisions. The mean force is
`m v² π d₀ n`. -/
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

/-- The component of the velocity `v` along the unit vector with the angle `θ`, if it is positive. -/
noncomputable def approach (v : Fin 2 → ℝ) (θ : ℝ) : ℝ := max 0 (v 0 * Real.cos θ + v 1 * Real.sin θ)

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

set_option linter.unusedVariables false in
/-- **Equation (8), averaged over the velocities** (`eq:8`), p. 10: for the velocity distribution `μ` of
the point particles, the mean force is `m π d₀ n` times the mean square of the velocity. The points of
the surface of the central particle are at the angles `θ`. -/
theorem equation8_mean (m d₀ n : ℝ) (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ c, Integrable (fun v ↦ v c ^ 2) μ) :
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

/-- **The central particle moves too** (`eq:8`), p. 9. The paper takes it at rest for convenience. If
both particles of a collision have velocities with the distribution `μ`, independent and with the mean
zero, the relative velocity decides the rate of the collisions and the impulse, and the mean force is
the same. -/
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
`1/2 ∑_i ∑_j r_ij F_ij` with `r_ij = d₀` is `(N m v² / 2) π d₀² n`. -/
theorem equation9 {N : ℕ} (F : Fin N → Fin N → ℝ) (m v2 d₀ n : ℝ)
    (h8 : ∀ i, ∑ j with j ≠ i, F i j = m * v2 * Real.pi * d₀ * n) :
    1 / 2 * ∑ i, ∑ j with j ≠ i, d₀ * F i j = N * m * v2 / 2 * (Real.pi * d₀ ^ 2 * n) := by
  simp only [← Finset.mul_sum, h8, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

end Metropolis1953
