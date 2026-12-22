module

public import Metropolis1953.External.Mayer1940.RigidDisks
public import Metropolis1953.VirialExpansion.Diagrams

/-! # Section V: the cluster integrals

The integrals `A_{i,k}` as volumes, for any diameter and by trials with random positions, and the
irreducible integrals of Mayer's theory as sums of them. -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory ProbabilityTheory

/-- **The cluster integral for the diameter `d`** (`V:cluster-integrals`), p. 14: the volume for which the
bonds are established, with one particle fixed, divided by `(π d²)ⁿ`, does not depend on `d`. -/
theorem bondedVolume_diameter {n : ℕ} (bonds : List (Fin (n + 1) × Fin (n + 1))) {d : ℝ} (hd : 0 < d) :
    volume.real {y : Fin n → Fin 2 → ℝ | ∀ b ∈ bonds,
      √(∑ k, ((Fin.cons 0 y : Fin (n + 1) → Fin 2 → ℝ) b.1 k -
        (Fin.cons 0 y : Fin (n + 1) → Fin 2 → ℝ) b.2 k) ^ 2) < d} / (Real.pi * d ^ 2) ^ n =
      bondedVolume n bonds := by
  sorry

/-- The cluster integral depends only on the diagram: it is the same for two sets of bonds with isomorphic
graphs (`V:cluster-integrals`). -/
theorem bondedVolume_congr {n : ℕ} {b b' : List (Fin (n + 1) × Fin (n + 1))}
    (h : Nonempty (bondGraph b ≃g bondGraph b')) : bondedVolume n b = bondedVolume n b' := by
  sorry

/-- **The trials** (`V:trials`), p. 14. Particle 1 is at the origin, and particles 2, 3, 4 and 5 are put
down at random, subject to `f₁₂ = f₂₃ = f₃₄ = f₁₅ = 1`. The probability of `f₄₅ = 1` is `A₅,₅`. The
particles are numbered from zero here. -/
theorem trials :
    (volume[|{y : Fin 4 → Fin 2 → ℝ | ∀ b ∈ [((0 : Fin 5), (1 : Fin 5)), (1, 2), (2, 3), (0, 4)],
        √(∑ k, ((Fin.cons 0 y : Fin 5 → Fin 2 → ℝ) b.1 k -
          (Fin.cons 0 y : Fin 5 → Fin 2 → ℝ) b.2 k) ^ 2) < 1}]).real
      {y : Fin 4 → Fin 2 → ℝ | √(∑ k, ((Fin.cons 0 y : Fin 5 → Fin 2 → ℝ) 3 k -
        (Fin.cons 0 y : Fin 5 → Fin 2 → ℝ) 4 k) ^ 2) < 1} = bondedVolume 4 pentagon := by
  sorry

/-- The irreducible integral of two particles: minus the area of the circle of radius one. -/
theorem irreducibleIntegral_one :
    (Mayer1940.rigidDisks 1).irreducibleIntegral volume 1 = -Real.pi := by
  sorry

/-- The irreducible integral of three particles. -/
theorem irreducibleIntegral_two :
    (Mayer1940.rigidDisks 1).irreducibleIntegral volume 2 = -Real.pi ^ 2 * A33 := by
  sorry

/-- The irreducible integral of four particles. -/
theorem irreducibleIntegral_three :
    (Mayer1940.rigidDisks 1).irreducibleIntegral volume 3 =
      Real.pi ^ 3 * (3 * A44 - 6 * A45 + A46) := by
  sorry

/-- The irreducible integral of five particles. -/
theorem irreducibleIntegral_four :
    (Mayer1940.rigidDisks 1).irreducibleIntegral volume 4 = -Real.pi ^ 4 * fiveParticleSum := by
  sorry

end Metropolis1953
