module

public import Metropolis1953.Defs

/-! # Section V: the values of the coefficients

The integrals `A₃,₃`, `A₄,₄` and `A₄,₅` in closed form, and the numbers of equation (14). -/

@[expose] public section

namespace Metropolis1953

/-- **The triangle** (`V:algebraic`), p. 14. -/
theorem A33_eq : A33 = 1 - 3 * √3 / (4 * Real.pi) := by
  sorry

/-- **The square** (`V:algebraic`), p. 14. -/
theorem A44_eq : A44 = 1 - 16 / (3 * Real.pi ^ 2) := by
  sorry

/-- **The square with a diagonal** (`V:algebraic`), p. 14. -/
theorem A45_eq : A45 = 1 - √3 / Real.pi - 5 / (6 * Real.pi ^ 2) := by
  sorry

/-- **Equation (14), the first two coefficients** (`eq:14`), p. 15: `C₁ = 1.813799` and
`C₂ = 2.57269`. -/
theorem equation14 : |C₁ - 1.813799| < 0.0000005 ∧ |C₂ - 2.57269| < 0.000005 := by
  sorry

/-- **Equation (14), the third coefficient** (`eq:14`, `V:ratio`), p. 15: the measured ratio `0.752` gives
the printed `C₃ = 3.179`, up to the rounding of the ratio, if it is that of `A₄,₆` to `A₄,₅`. The paper
prints `A₄,₆ / A₄,₄`, with which `C₃` would be less than `2.76`. -/
theorem equation14_C₃ :
    (A46 / A45 = 0.752 → |C₃ - 3.179| < 0.001) ∧ (A46 / A44 = 0.752 → C₃ < 2.76) := by
  sorry

/-- **Equation (14), the fourth coefficient** (`eq:14`), p. 15: with the measured value `0.585` of the sum
over the diagrams, `C₄ = 8 π⁴ (0.585) / 135 = 3.38`. The paper prints `8 π³ (0.585) / 135`, which is less
than `1.08`. -/
theorem equation14_C₄ :
    (fiveParticleSum = 0.585 → |C₄ - 3.38| < 0.005) ∧ 8 * Real.pi ^ 3 * 0.585 / 135 < 1.08 := by
  sorry

end Metropolis1953
