module

public import Metropolis1953.Defs
public import Mathlib.Probability.StrongLaw

/-! # Section II: the Monte Carlo method with random configurations

Each particle is put at a random position, and the configuration gets the weight `exp (-E / kT)` (p. 5).
For close-packed configurations the weight is very small with high probability; for rigid spheres, it is
zero except with a probability that is computed here. -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory ProbabilityTheory Filter Topology

variable {D N : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The law of a random configuration: every particle has the uniform distribution on the square,
independently of the others. -/
noncomputable def uniformConfiguration (D N : ℕ) (L : ℝ) [Fact (0 < L)] :
    Measure (Configuration D N L) :=
  volume[|Set.univ]

/-- **The naive method** (`II:naive`), p. 5: the average of `F` over independent random configurations
with the weights `exp (-E / kT)` tends to the canonical average, for a potential bounded from below. -/
theorem naive_method {V : ℝ → ℝ} (hV : Measurable V) (hbelow : ∃ c, ∀ r, 0 ≤ r → c ≤ V r) {kT : ℝ}
    (hkT : 0 < kT) {F : Configuration D N L → ℝ} (hF : Measurable F) (hb : ∃ K, ∀ x, |F x| ≤ K) :
    ∀ᵐ X ∂Measure.infinitePi fun _ : ℕ ↦ uniformConfiguration D N L,
      Tendsto (fun M : ℕ ↦ (∑ j ∈ range M, F (X j) * Real.exp (-energy V (X j) / kT)) /
        ∑ j ∈ range M, Real.exp (-energy V (X j) / kT)) atTop (𝓝 (canonicalAverage V kT F)) := by
  sorry

/-- **The naive method is not practical** (`II:naive-impractical`), p. 5, for rigid spheres: a random
configuration has no overlap with a probability of at most `∏_{i<N} (1 - i π d₀² / 4 L²)`. Each sphere
excludes the disc of diameter `d₀` around its centre for the centres of the others. -/
theorem noOverlap_le {d₀ : ℝ} (hd : 0 < d₀) (hdL : d₀ ≤ L) :
    (uniformConfiguration 2 N L).real {x | NoOverlap d₀ x} ≤
      ∏ i ∈ range N, max 0 (1 - i * (Real.pi * d₀ ^ 2 / (4 * L ^ 2))) := by
  sorry

/-- For the paper's system of 224 spheres in the unit square, with the diameter `d₀ = (1 - 2^(ν - 8)) / 14`
and `ν ≤ 7`, the probability is less than `10⁻¹¹` (`II:naive-impractical`). -/
theorem noOverlap_lt {ν : ℝ} (hν : ν ≤ 7) :
    (uniformConfiguration 2 224 1).real {x | NoOverlap ((1 - 2 ^ (ν - 8)) / 14) x} < 1e-11 := by
  sorry

end Metropolis1953
