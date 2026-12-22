module

public import Metropolis1953.VirialExpansion.ClusterIntegrals

/-! # Section V: the virial expansion (13) -/

@[expose] public section

namespace Metropolis1953

open MeasureTheory Filter Topology

/-- **Equation (13)** (`eq:13`), p. 14, in the limit of large systems. For `N` rigid spheres of diameter
`d₀` in a periodic square with the area `a` per particle, `log (Z / N!) / N` tends to `F (a)`; the
derivative `P (a)` of `F` is the pressure divided by `kT`, and with `A₀ / A = (√3 / 2) d₀² / a`,
`P A / N kT - 1 = C₁ (A₀ / A) + C₂ (A₀ / A)² + C₃ (A₀ / A)³ + C₄ (A₀ / A)⁴ + O (A₀ / A)⁵`. -/
theorem equation13 {d₀ : ℝ} (hd : 0 < d₀) :
    ∃ a₀ > 0, ∃ F P : ℝ → ℝ,
      (∀ a > a₀, Tendsto (fun N : ℕ ↦
        Real.log (configurationIntegral N d₀ √(N * a) / N.factorial) / N) atTop (𝓝 (F a))) ∧
      (∀ a > a₀, HasDerivAt F (P a) a) ∧
      ∃ K, ∀ a > a₀, ∀ x, x = √3 / 2 * d₀ ^ 2 / a →
        |P a * a - 1 - (C₁ * x + C₂ * x ^ 2 + C₃ * x ^ 3 + C₄ * x ^ 4)| ≤ K * x ^ 5 := by
  sorry

end Metropolis1953
