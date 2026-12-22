module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProductMeasure

/-! # Iterated random maps

A point moves under a sequence of maps `f n`, periodic in `n`, that take independent random numbers with
the same law `ν`. If the probability of reaching a set after a number of periods has a lower bound that
does not depend on the point at first (Doeblin's condition), the law of the point after `n` steps tends
to the stationary law at a geometric rate, and time averages tend to the averages of the stationary
law. -/

@[expose] public section

namespace RandomMaps

open MeasureTheory Finset Filter Topology

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- The point after `n` steps from `x₀`, with the random numbers `u`. -/
def trajectory (f : ℕ → X → U → X) (x₀ : X) (u : ℕ → U) : ℕ → X
  | 0 => x₀
  | n + 1 => f n (trajectory f x₀ u n) (u n)

variable {f : ℕ → X → U → X} {p m : ℕ} {ν : Measure U} [IsProbabilityMeasure ν] {π : Measure X}
  [IsProbabilityMeasure π] {A : Set X} {φ : Measure X}

/-- **Doeblin's theorem** for iterated random maps with the period `p`. The set `A` is invariant, the law
`π` is stationary for each map and has its mass on `A`, and after `m` periods the law of the point is at
least the nonzero measure `φ`, whatever the point of `A` was at first. -/
theorem exists_geometric_bound (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) (hp : 0 < p)
    (hper : ∀ n, f (n + p) = f n) (hA : MeasurableSet A) (hπA : π Aᶜ = 0)
    (hinv : ∀ n, ∀ x ∈ A, ∀ u, f n x u ∈ A)
    (hπ : ∀ n B, MeasurableSet B → ∫⁻ x, ν {u | f n x u ∈ B} ∂π = π B) (hm : 0 < m) (hφ : φ ≠ 0)
    (hmin : ∀ x ∈ A, ∀ B, MeasurableSet B →
      φ B ≤ Measure.infinitePi (fun _ : ℕ ↦ ν) {u | trajectory f x u (m * p) ∈ B}) :
    ∃ C, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ A, ∀ (n : ℕ) (B : Set X), MeasurableSet B →
      |(Measure.infinitePi fun _ : ℕ ↦ ν).real {u | trajectory f x u n ∈ B} - π.real B| ≤ C * r ^ n := by
  sorry

/-- **The law of large numbers** for iterated random maps under Doeblin's condition: the time average of
a bounded function tends to its average for the stationary law, with probability one. -/
theorem ae_tendsto_average (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) (hp : 0 < p)
    (hper : ∀ n, f (n + p) = f n) (hA : MeasurableSet A) (hπA : π Aᶜ = 0)
    (hinv : ∀ n, ∀ x ∈ A, ∀ u, f n x u ∈ A)
    (hπ : ∀ n B, MeasurableSet B → ∫⁻ x, ν {u | f n x u ∈ B} ∂π = π B) (hm : 0 < m) (hφ : φ ≠ 0)
    (hmin : ∀ x ∈ A, ∀ B, MeasurableSet B →
      φ B ≤ Measure.infinitePi (fun _ : ℕ ↦ ν) {u | trajectory f x u (m * p) ∈ B})
    {F : X → ℝ} (hF : Measurable F) (hb : ∃ K, ∀ x, |F x| ≤ K) {x : X} (hx : x ∈ A) :
    ∀ᵐ u ∂Measure.infinitePi fun _ : ℕ ↦ ν,
      Tendsto (fun M : ℕ ↦ (∑ j ∈ Icc 1 M, F (trajectory f x u j)) / M) atTop (𝓝 (∫ x, F x ∂π)) := by
  sorry

end RandomMaps
