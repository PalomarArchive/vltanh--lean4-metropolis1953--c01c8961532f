module

public import Metropolis1953.Basic.RandomMaps
public import Metropolis1953.Method.Moves

/-! # Section II: the method for the particles in the periodic square

The configurations of the method have, after many moves, the canonical probabilities, and the mean over
the moves is the canonical average, equation (4). The potential is bounded from below at bounded
distances and bounded from above away from the distance zero, where it may tend to infinity, as for the
usual potentials of molecules. -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory Filter Topology

variable {D N : ℕ} {L : ℝ} [Fact (0 < L)] [NeZero N]

/-- **The method chooses configurations with the canonical probability** (`II:canonical`), pp. 6 to 8:
after `n` moves the probability of a set of configurations differs from its canonical probability by at
most `C rⁿ` with `r < 1`, for every configuration at first and every set. -/
theorem convergence (hD : 0 < D) {V : ℝ → ℝ} (hV : Measurable V)
    (hbelow : ∀ R, BddBelow (V '' Set.Icc 0 R)) (habove : ∀ δ > 0, ∀ R, BddAbove (V '' Set.Icc δ R))
    {kT α : ℝ} (hkT : 0 < kT) (hα : 0 < α) :
    ∃ C, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ (x₀ : Configuration D N L) (n : ℕ) (B : Set (Configuration D N L)),
      MeasurableSet B →
      |(randomNumbers D).real {u | run V kT α x₀ u n ∈ B} - canonicalAverage V kT (B.indicator 1)| ≤
        C * r ^ n := by
  sorry

/-- **Equation (4)** (`eq:4`), p. 6: the mean `1 / M ∑_{j=1}^M F_j` of a property `F` over the
configurations after the moves, in which a configuration is counted again when a move is forbidden,
tends to the canonical average of `F`. -/
theorem equation4 (hD : 0 < D) {V : ℝ → ℝ} (hV : Measurable V)
    (hbelow : ∀ R, BddBelow (V '' Set.Icc 0 R)) (habove : ∀ δ > 0, ∀ R, BddAbove (V '' Set.Icc δ R))
    {kT α : ℝ} (hkT : 0 < kT) (hα : 0 < α) {F : Configuration D N L → ℝ} (hF : Measurable F)
    (hb : ∃ K, ∀ x, |F x| ≤ K) (x₀ : Configuration D N L) :
    ∀ᵐ u ∂randomNumbers D,
      Tendsto (fun M : ℕ ↦ (∑ j ∈ Icc 1 M, F (run V kT α x₀ u j)) / M) atTop
        (𝓝 (canonicalAverage V kT F)) := by
  sorry

end Metropolis1953
