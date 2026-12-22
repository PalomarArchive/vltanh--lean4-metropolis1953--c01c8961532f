module

public import Metropolis1953.Calculation.Parameters

/-! # Section IV: Table I

The columns of Table I (p. 16) that follow from formulas: the ratio `A / A₀` from equation (11), the four
term virial expansion `X₃` from equation (14), and `P A₀ / N kT = (1 + X₁) A₀ / A` from the results `X₁` of
the calculation. The numbers are compared with the printed ones; half a unit of the last printed digit
is the error of rounding. -/

@[expose] public section

namespace Metropolis1953

/-- The right side of equation (14) without the last term, for `x = A₀ / A`. -/
noncomputable def virialSum (x : ℝ) : ℝ :=
  1.813799 * x + 2.57269 * x ^ 2 + 3.179 * x ^ 3 + 3.38 * x ^ 4

/-- **Table I, the column `A / A₀`** (`IV:table`), p. 16. At `ν = 6.5` the value is `2.41775`, where the
paper prints `2.41751`. -/
theorem table_areaRatio :
    |areaRatio 2 - 1.04269| < 0.000005 ∧ |areaRatio 4 - 1.14957| < 0.000005 ∧
    |areaRatio 5 - 1.31966| < 0.000005 ∧ |areaRatio 5.5 - 1.4909| < 0.00005 ∧
    |areaRatio 6 - 1.7962| < 0.00005 ∧ |areaRatio 6.25 - 2.04616| < 0.000005 ∧
    |areaRatio 6.5 - 2.41775| < 0.000005 ∧ |areaRatio 7 - 4.04145| < 0.000005 := by
  sorry

/-- **Table I, the column `X₃`** (`IV:table`), p. 16: the four term virial expansion. -/
theorem table_virial :
    |virialSum (1 / areaRatio 2) - 9.77| < 0.005 ∧ |virialSum (1 / areaRatio 4) - 7.55| < 0.005 ∧
    |virialSum (1 / areaRatio 5) - 5.35| < 0.005 ∧ |virialSum (1 / areaRatio 5.5) - 4.02| < 0.005 ∧
    |virialSum (1 / areaRatio 6) - 2.680| < 0.0005 ∧ |virialSum (1 / areaRatio 6.25) - 2.065| < 0.0005 ∧
    |virialSum (1 / areaRatio 6.5) - 1.514| < 0.0005 ∧ |virialSum (1 / areaRatio 7) - 0.667| < 0.0005 := by
  sorry

/-- **Table I, the column `P A₀ / N kT`** (`IV:table`), p. 16, from the printed values of
`X₁ = P A / N kT - 1`. The first two entries differ from the quotient by slightly more than half a unit of
the last digit, as they can when `X₁` is rounded. -/
theorem table_pressure :
    |(1 + 49.17) / areaRatio 2 - 48.11| < 0.006 ∧ |(1 + 13.95) / areaRatio 4 - 13.01| < 0.006 ∧
    |(1 + 6.43) / areaRatio 5 - 5.63| < 0.005 ∧ |(1 + 4.41) / areaRatio 5.5 - 3.63| < 0.005 ∧
    |(1 + 2.929) / areaRatio 6 - 2.187| < 0.0005 ∧ |(1 + 2.186) / areaRatio 6.25 - 1.557| < 0.0005 ∧
    |(1 + 1.486) / areaRatio 6.5 - 1.028| < 0.0005 ∧ |(1 + 0.6766) / areaRatio 7 - 0.4149| < 0.00005 := by
  sorry

end Metropolis1953
