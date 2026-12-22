module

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
  sorry

/-- In an elastic collision of two particles of the same mass `m` the impulse is `m` times the component
of the relative velocity along the line of centres (`eq:8`). -/
theorem elastic_collision {m J : ℝ} (hm : 0 < m) (hJ : J ≠ 0) {e v v' w w' : Fin 2 → ℝ}
    (he : ∑ c, e c ^ 2 = 1) (hv : ∀ c, m * v' c = m * v c - J * e c)
    (hw : ∀ c, m * w' c = m * w c + J * e c)
    (hel : ∑ c, v' c ^ 2 + ∑ c, w' c ^ 2 = ∑ c, v c ^ 2 + ∑ c, w c ^ 2) :
    J = m * ∑ c, (v c - w c) * e c := by
  sorry

/-- **Equation (8)** (`eq:8`), pp. 9 and 10, for one speed `v`: in the time `Δt` the particles in an area
`2 π d₀ v cos φ Δt` collide, each with the average force `2 m v cos φ / Δt`. All angles `φ` in
`(-π, π)` are equally probable, and those with `|φ| < π / 2` give collisions. The mean force is
`m v² π d₀ n`. -/
theorem equation8 (m v d₀ n : ℝ) {Δt : ℝ} (hΔ : Δt ≠ 0) :
    1 / (2 * Real.pi) * ∫ φ in (-(Real.pi / 2))..(Real.pi / 2),
        n * (2 * Real.pi * d₀ * v * Real.cos φ * Δt) * (2 * m * v * Real.cos φ / Δt) =
      m * v ^ 2 * Real.pi * d₀ * n := by
  sorry

/-- The component of the velocity `v` along the unit vector with the angle `θ`, if it is positive. -/
noncomputable def approach (v : Fin 2 → ℝ) (θ : ℝ) : ℝ := max 0 (v 0 * Real.cos θ + v 1 * Real.sin θ)

/-- **Equation (8), averaged over the velocities** (`eq:8`), p. 10: for the velocity distribution `μ` of
the point particles, the mean force is `m π d₀ n` times the mean square of the velocity. The points of
the surface of the central particle are at the angles `θ`. -/
theorem equation8_mean (m d₀ n : ℝ) (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ c, Integrable (fun v ↦ v c ^ 2) μ) :
    ∫ v, (∫ θ in (0 : ℝ)..(2 * Real.pi), n * d₀ * approach v θ * (2 * m * approach v θ)) ∂μ =
      m * (∫ v, ∑ c, v c ^ 2 ∂μ) * Real.pi * d₀ * n := by
  sorry

/-- **The central particle moves too** (`eq:8`), p. 9. The paper takes it at rest for convenience. If
both particles of a collision have velocities with the distribution `μ`, independent and with the mean
zero, the relative velocity decides the rate of the collisions and the impulse, and the mean force is
the same. -/
theorem equation8_moving (m d₀ n : ℝ) (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ c, Integrable (fun v ↦ v c ^ 2) μ) (h0 : ∀ c, ∫ v, v c ∂μ = 0) :
    ∫ w, ∫ v, (∫ θ in (0 : ℝ)..(2 * Real.pi),
        n * d₀ * approach (v - w) θ * (m * approach (v - w) θ)) ∂μ ∂μ =
      m * (∫ v, ∑ c, v c ^ 2 ∂μ) * Real.pi * d₀ * n := by
  sorry

/-- **Equation (9)** (`eq:9`), p. 10: with the mean force (8) on each of the `N` particles, the sum
`1/2 ∑_i ∑_j r_ij F_ij` with `r_ij = d₀` is `(N m v² / 2) π d₀² n`. -/
theorem equation9 {N : ℕ} (F : Fin N → Fin N → ℝ) (m v2 d₀ n : ℝ)
    (h8 : ∀ i, ∑ j with j ≠ i, F i j = m * v2 * Real.pi * d₀ * n) :
    1 / 2 * ∑ i, ∑ j with j ≠ i, d₀ * F i j = N * m * v2 / 2 * (Real.pi * d₀ ^ 2 * n) := by
  sorry

end Metropolis1953
