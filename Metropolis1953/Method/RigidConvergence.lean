module

public import Metropolis1953.Basic.RandomMaps
public import Metropolis1953.Method.Convergence
public import Metropolis1953.Method.RigidSpheres

/-! # Section II: small rigid spheres

For rigid spheres that are small compared with the square and the maximum displacement, the method is
ergodic, and its configurations have, after many moves, the canonical probabilities. -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory Filter Topology

variable {D N : ℕ} {L : ℝ} [NeZero N]

variable [Fact (0 < L)]

/-- **The method for small rigid spheres** (`II:canonical`, `II:reach`): for every diameter up to some
`δ > 0`, the probabilities after `n` moves tend to those of the canonical ensemble, in which all
configurations without overlap have the same probability density. -/
theorem rigid_convergence (hD : 0 < D) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ d₀ ≤ δ, ∃ C, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x₀ : Configuration D N L, NoOverlap d₀ x₀ →
      ∀ (n : ℕ) (B : Set (Configuration D N L)), MeasurableSet B →
        |(randomNumbers D).real {u | rigidRun d₀ α x₀ (fun m ↦ (u m).1) n ∈ B} -
          volume.real (B ∩ {x | NoOverlap d₀ x}) / volume.real {x : Configuration D N L | NoOverlap d₀ x}| ≤
          C * r ^ n := by
  sorry

/-- **Equation (4) for small rigid spheres** (`eq:4`): the mean over the moves tends to the mean over the
configurations without overlap. -/
theorem rigid_equation4 (hD : 0 < D) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ d₀ ≤ δ, ∀ F : Configuration D N L → ℝ, Measurable F → (∃ K, ∀ x, |F x| ≤ K) →
      ∀ x₀ : Configuration D N L, NoOverlap d₀ x₀ → ∀ᵐ u ∂randomNumbers D,
        Tendsto (fun M : ℕ ↦ (∑ j ∈ Icc 1 M, F (rigidRun d₀ α x₀ (fun m ↦ (u m).1) j)) / M) atTop
          (𝓝 ((∫ x in {x | NoOverlap d₀ x}, F x) /
            volume.real {x : Configuration D N L | NoOverlap d₀ x})) := by
  sorry

end Metropolis1953
