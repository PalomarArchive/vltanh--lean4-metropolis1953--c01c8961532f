module

public import Metropolis1953.Method.Moves

/-! # Section II: rigid spheres

For rigid spheres the energy is zero or infinite, and a move is made or not without a game of chance
(pp. 8 and 9). The method is ergodic for small spheres. It is not for every diameter: three spheres in a
square with periodic boundary conditions can be locked in a cyclic order. -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory Filter Topology

variable {D N : ℕ} {L : ℝ} [NeZero N]

/-- A move never makes rigid spheres overlap (`II:rigid`). -/
theorem noOverlap_rigidRun {d₀ α : ℝ} {x₀ : Configuration D N L} (h₀ : NoOverlap d₀ x₀)
    (ξ : ℕ → Fin D → ℝ) (n : ℕ) : NoOverlap d₀ (rigidRun d₀ α x₀ ξ n) := by
  sorry

/-- **No game of chance** (`II:rigid`), pp. 8 and 9: rigid spheres are the particles with the potential
`K` for distances less than `d₀`, and zero from there on, where `K` is infinite. For every large enough
`K` the general method makes the same moves as the method for rigid spheres. -/
theorem run_eq_rigidRun {d₀ α kT : ℝ} (hkT : 0 < kT) {x₀ : Configuration D N L} (h₀ : NoOverlap d₀ x₀)
    {u : ℕ → (Fin D → ℝ) × ℝ} (hu : ∀ m, 0 < (u m).2) (n : ℕ) :
    ∃ K₀, ∀ K ≥ K₀, run (fun r ↦ if r < d₀ then K else 0) kT α x₀ u n =
      rigidRun d₀ α x₀ (fun m ↦ (u m).1) n := by
  sorry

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

/-- **The method is not ergodic for all rigid spheres** (`II:reach`). For three spheres of diameter
`0.51` in the periodic unit square, and a maximum displacement of at most `0.1`, there are a
configuration and an open set of configurations without overlap which the method never reaches from it,
even if configurations that differ by an interchange of the spheres are the same. Any two of the spheres
differ in each coordinate by more than `0.1`, so the cyclic orders of the three coordinates in the two
directions never change. -/
theorem rigid_not_ergodic {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1 / 10) :
    ∃ x₀ : Configuration 2 3 1, NoOverlap (51 / 100) x₀ ∧
      ∃ U : Set (Configuration 2 3 1), IsOpen U ∧ U.Nonempty ∧ (∀ x ∈ U, NoOverlap (51 / 100) x) ∧
        ∀ (σ : Equiv.Perm (Fin 3)) (ξ : ℕ → Fin 2 → ℝ), (∀ m k, |ξ m k| ≤ 1) →
          ∀ n, rigidRun (51 / 100) α x₀ ξ n ∘ σ ∉ U := by
  sorry

end Metropolis1953
