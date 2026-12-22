module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Metropolis1953.Defs

/-! # Section III A: the equation of state in the canonical ensemble

The pressure is `kT` times the derivative of the logarithm of the configuration integral with respect to
the area. Equation (10) gives it by the density `n` of the other particles at the surface of a particle.
-/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory Filter Topology

/-- The configurations in the square `[0, L)²` without overlap have the volume of those of the periodic
square. -/
theorem configurationIntegral_eq {N : ℕ} {L : ℝ} [Fact (0 < L)] (d₀ : ℝ) :
    configurationIntegral N d₀ L = volume.real {x : Configuration 2 N L | NoOverlap d₀ x} := by
  sorry

/-- **The equivalent problem** (`IIIB:scaling`), pp. 10 and 11: a fixed diameter `d₀` in a square of side
`L` is equivalent to the diameter `d₀ / L` in the unit square. -/
theorem configurationIntegral_scaling (N : ℕ) (d₀ : ℝ) {L : ℝ} (hL : 0 < L) :
    configurationIntegral N d₀ L = L ^ (2 * N) * configurationIntegral N (d₀ / L) 1 := by
  sorry

/-- The same for the density near the surface of a particle: `n A` depends on `d₀ / L` only
(`IIIB:scaling`). -/
theorem densityNearContact_scaling (N : ℕ) (d₀ : ℝ) {L : ℝ} (hL : 0 < L) (ε : ℝ) :
    densityNearContact N d₀ L ε * L ^ 2 = densityNearContact N (d₀ / L) 1 (ε / L) := by
  sorry

/-- **Equation (10)** (`eq:10`), p. 10: the average density of the other particles near the surface of a
particle has a limit `n` at the surface, and the pressure `P = kT d(log Z) / dA` satisfies
`P A = N kT (1 + π d₀² n / 2)`. -/
theorem equation10 {N : ℕ} {d₀ A : ℝ} (hd : 0 < d₀) (hA : 0 < A)
    (hZ : 0 < configurationIntegral N d₀ √A) (kT : ℝ) :
    ∃ n, Tendsto (densityNearContact N d₀ √A) (𝓝[>] 0) (𝓝 n) ∧
      HasDerivAt (fun A ↦ kT * Real.log (configurationIntegral N d₀ √A))
        (N * kT / A * (1 + Real.pi * d₀ ^ 2 * n / 2)) A := by
  sorry

end Metropolis1953
