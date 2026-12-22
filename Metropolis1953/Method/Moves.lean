module

public import Metropolis1953.Defs

/-! # Section II: the moves

The displacement (3), the chance of a move that increases the energy, the symmetry of the a priori
probabilities, and what the particles can reach. -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory ProbabilityTheory

variable {D N : ℕ} {L : ℝ}

/-- **Equation (3)** (`eq:3`), pp. 5 and 6: after the displacement of a particle, it is equally likely to
be anywhere in the square of side `2 α` centred at its original position. -/
theorem equation3 {α : ℝ} (hα : 0 < α) (X : Fin D → ℝ) :
    (moveNumbers D).map (fun u k ↦ X k + α * u.1 k) =
      volume[|Set.univ.pi fun k ↦ Set.Ioo (X k - α) (X k + α)] := by
  sorry

/-- **The game of chance** (`II:chance`), p. 6: a move that increases the energy by `ΔE` is allowed with
the probability `exp (-ΔE / kT)`. -/
theorem chance {ΔE kT : ℝ} (hΔ : 0 ≤ ΔE) (hkT : 0 < kT) :
    (moveNumbers D).real {u | u.2 < Real.exp (-ΔE / kT)} = Real.exp (-ΔE / kT) := by
  sorry

/-- **Only the moved particle changes its place** (`II:symmetric`), p. 7: the a priori probability is zero
unless the two states differ only in the position of the particle `i`, and this by at most `α` in each
coordinate. -/
theorem displaced_support {α : ℝ} (hα : 0 ≤ α) (i : Fin N) (x : Configuration D N L) :
    ∀ᵐ u ∂moveNumbers D, (∀ j, j ≠ i → displaced α i x u.1 j = x j) ∧
      ∀ k, ‖displaced α i x u.1 i k - x i k‖ ≤ α := by
  sorry

variable [Fact (0 < L)]

/-- **The a priori probabilities are symmetric** (`II:symmetric`), p. 7: `P_rs = P_sr`. A displacement
carries as much of the volume of `A` into `B` as of the volume of `B` into `A`. -/
theorem displaced_symmetric (α : ℝ) (i : Fin N) {A B : Set (Configuration D N L)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫⁻ x in A, moveNumbers D {u | displaced α i x u.1 ∈ B} =
      ∫⁻ x in B, moveNumbers D {u | displaced α i x u.1 ∈ A} := by
  sorry

/-- **The canonical distribution is stationary** (`II:canonical`): a move of any particle leaves it
unchanged. -/
theorem move_stationary {V : ℝ → ℝ} (hV : Measurable V) {kT : ℝ} (hkT : 0 < kT) (α : ℝ) (i : Fin N)
    {B : Set (Configuration D N L)} (hB : MeasurableSet B) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-energy V x / kT)) * moveNumbers D {u | move V kT α i x u ∈ B} =
      ∫⁻ x in B, ENNReal.ofReal (Real.exp (-energy V x / kT)) := by
  sorry

variable [NeZero N]

/-- **Any point can be reached** (`II:reach`), p. 7: a large enough number of moves takes the particles
from any configuration into any open set of configurations, with a positive probability, when the energy
is finite. For rigid spheres see `rigid_not_ergodic`. -/
theorem reach {V : ℝ → ℝ} (hV : Measurable V) {kT α : ℝ} (hkT : 0 < kT) (hα : 0 < α) :
    ∃ n₀, ∀ n ≥ n₀, ∀ (x₀ : Configuration D N L) (U : Set (Configuration D N L)), IsOpen U → U.Nonempty →
      0 < randomNumbers D {u | run V kT α x₀ u n ∈ U} := by
  sorry

/-- **Small steps** (`II:small-steps`), p. 8: if the maximum displacement `α` is too small, the system
moves slowly. In `n` moves a coordinate of a particle changes by at most `α (n / N + 1)`. -/
theorem small_steps (V : ℝ → ℝ) (kT : ℝ) {α : ℝ} (hα : 0 ≤ α) (x₀ : Configuration D N L)
    {u : ℕ → (Fin D → ℝ) × ℝ} (hu : ∀ m k, |(u m).1 k| ≤ 1) (n : ℕ) (i : Fin N) (k : Fin D) :
    ‖run V kT α x₀ u n i k - x₀ i k‖ ≤ α * (n / N + 1) := by
  sorry

end Metropolis1953
