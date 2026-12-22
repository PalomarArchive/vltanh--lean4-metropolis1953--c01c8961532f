module

public import Metropolis1953.VirialExpansion.ClusterIntegrals

/-! # Section V: the virial expansion (13) -/

@[expose] public section

namespace Metropolis1953

open MeasureTheory Filter Topology

/-- **Equation (13)** (`eq:13`), p. 14, in the limit of large systems. For `N` rigid spheres of
diameter `d₀` in a periodic square with the area `a` per particle, `log (Z / N!) / N` tends to
`F (a)`; the derivative `P (a)` of `F` is the pressure divided by `kT`, and with
`A₀ / A = (√3 / 2) d₀² / a`,
`P A / N kT - 1 = C₁ (A₀ / A) + C₂ (A₀ / A)² + C₃ (A₀ / A)³ + C₄ (A₀ / A)⁴ + O (A₀ / A)⁵`. `C₄` has
the factor `8 π⁴ / 135`, where the paper prints `8 π³ / 135`. -/
theorem equation13 {d₀ : ℝ} (hd : 0 < d₀) :
    ∃ a₀ > 0, ∃ F P : ℝ → ℝ,
      (∀ a > a₀, Tendsto (fun N : ℕ ↦
        Real.log (configurationIntegral N d₀ √(N * a) / N.factorial) / N) atTop (𝓝 (F a))) ∧
      (∀ a > a₀, HasDerivAt F (P a) a) ∧
      ∃ K, ∀ a > a₀, ∀ x, x = √3 / 2 * d₀ ^ 2 / a →
        |P a * a - 1 - (C₁ * x + C₂ * x ^ 2 + C₃ * x ^ 3 + C₄ * x ^ 4)| ≤ K * x ^ 5 := by
  obtain ⟨a₀, ha₀, F, P, h1, h2, K, hK⟩ := Mayer1940.virial_expansion d₀
  have h3 : (0 : ℝ) < √3 := by positivity
  have h3' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨a₀, ha₀, F, P, h1, h2, K / (√3 / 2 * d₀ ^ 2) ^ 5, fun a ha x hx ↦ ?_⟩
  have ha' : 0 < a := ha₀.trans ha
  have hsum : ∑ k ∈ Finset.Icc (2 : ℕ) 5, (k - 1 : ℝ) / k.factorial *
      (Mayer1940.rigidDisks d₀).irreducibleIntegral volume (k - 1) * (a⁻¹) ^ (k - 1) =
      -(C₁ * x + C₂ * x ^ 2 + C₃ * x ^ 3 + C₄ * x ^ 4) := by
    have h33 : (3 : ℝ) ^ (3 / 2 : ℝ) = √3 ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [show Finset.Icc (2 : ℕ) 5 = {2, 3, 4, 5} by rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [Nat.add_one_sub_one, Mayer1940.irreducibleIntegral_scaling hd,
      irreducibleIntegral_one, irreducibleIntegral_two, irreducibleIntegral_three,
      irreducibleIntegral_four, Nat.factorial]
    have hx1 : C₁ * x = Real.pi * (d₀ ^ 2 / (2 * a)) := by
      rw [C₁, hx]
      field_simp
    have hx2 : x ^ 2 = 3 * (d₀ ^ 2 / (2 * a)) ^ 2 := by
      rw [hx]
      linear_combination (d₀ ^ 2 / (2 * a)) ^ 2 * h3'
    have hx3 : C₃ * x ^ 3 =
        Real.pi ^ 3 * (6 * A45 - 3 * A44 - A46) * (d₀ ^ 2 / (2 * a)) ^ 3 := by
      rw [C₃, h33, hx]
      field_simp
    have hx4 : x ^ 4 = 9 * (d₀ ^ 2 / (2 * a)) ^ 4 := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, hx2]
      ring
    rw [hx1, hx2, hx3, hx4, C₂, C₄]
    push_cast
    ring
  have h := hK a ha
  rw [hsum] at h
  have hpow : K / (√3 / 2 * d₀ ^ 2) ^ 5 * x ^ 5 = K * (a⁻¹) ^ 5 := by
    rw [hx]
    field_simp
  rw [hpow]
  convert h using 2
  ring

end Metropolis1953
