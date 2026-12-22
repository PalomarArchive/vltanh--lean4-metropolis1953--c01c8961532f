module

public import ClusterExpansion.Torus.Limit
public import Metropolis1953.Defs

/-! # The virial expansion of J. E. Mayer and M. G. Mayer for rigid spheres in the plane

J. E. Mayer and M. G. Mayer, *Statistical Mechanics*, John Wiley and Sons, New York, 1940, pp. 277-291:
the pressure in powers of the density, with the irreducible cluster integrals as coefficients. The
theorems are those of the package `ClusterExpansion`; they are stated here for rigid spheres. -/

@[expose] public section

namespace Metropolis1953.Mayer1940

open Finset MeasureTheory Filter Topology

open scoped Classical in
/-- Mayer's function of rigid spheres of diameter `d₀` in the plane: `-1` when the spheres overlap, and
`0` otherwise. -/
noncomputable def rigidDisks (d₀ : ℝ) : RepulsiveInteraction (Fin 2 → ℝ) where
  toFun x := if √(∑ k, x k ^ 2) < d₀ then -1 else 0
  map_neg' := by sorry
  measurable' := by sorry
  neg_one_le' := by sorry
  nonpos' := by sorry

open scoped Classical in
/-- Mayer's function of rigid spheres of diameter `d₀` in the periodic square of side `L`. -/
noncomputable def periodicDisks (d₀ L : ℝ) : RepulsiveInteraction (Fin 2 → AddCircle L) where
  toFun x := if minDist x 0 < d₀ then -1 else 0
  map_neg' := by sorry
  measurable' := by sorry
  neg_one_le' := by sorry
  nonpos' := by sorry

/-- The two functions are the same in the square of side `L` centred at the origin. -/
theorem isPeriodization (d₀ L : ℝ) :
    RepulsiveInteraction.IsPeriodization (rigidDisks d₀) (periodicDisks d₀ L) := by
  sorry

/-- The configuration integral of Mayer's theory is the volume of the configurations without overlap. -/
theorem configIntegral_eq {N : ℕ} {L : ℝ} [Fact (0 < L)] (d₀ : ℝ) :
    (periodicDisks d₀ L).configIntegral volume N = configurationIntegral N d₀ L := by
  sorry

/-- The irreducible integral of `n + 1` spheres of diameter `d₀` is `d₀^(2n)` times that for the diameter
one. -/
theorem irreducibleIntegral_scaling {d₀ : ℝ} (hd : 0 < d₀) (n : ℕ) :
    (rigidDisks d₀).irreducibleIntegral volume n =
      d₀ ^ (2 * n) * (rigidDisks 1).irreducibleIntegral volume n := by
  sorry

/-- **The virial expansion of rigid spheres in the plane** in the limit of large systems. For `N` spheres
of diameter `d₀` in a periodic square with the area `a` per particle, `log (Z / N!) / N` tends to `F (a)`;
the derivative `P (a)` of `F` is the pressure divided by `kT`, and up to a multiple of `a⁻⁵`,
`P a = 1 - ∑_{k=2}^5 (k - 1) / k! D_k a^{-(k-1)}` with the irreducible integrals `D_k` of `k` particles. -/
theorem virial_expansion {d₀ : ℝ} (hd : 0 < d₀) :
    ∃ a₀ > 0, ∃ F P : ℝ → ℝ,
      (∀ a > a₀, Tendsto (fun N : ℕ ↦
        Real.log (configurationIntegral N d₀ √(N * a) / N.factorial) / N) atTop (𝓝 (F a))) ∧
      (∀ a > a₀, HasDerivAt F (P a) a) ∧
      ∃ K, ∀ a > a₀, |P a * a - (1 - ∑ k ∈ Icc (2 : ℕ) 5,
        (k - 1 : ℝ) / k.factorial * (rigidDisks d₀).irreducibleIntegral volume (k - 1) *
          (a⁻¹) ^ (k - 1))| ≤ K * (a⁻¹) ^ 5 := by
  sorry

end Metropolis1953.Mayer1940
