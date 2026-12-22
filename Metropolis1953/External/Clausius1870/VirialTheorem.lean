module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The virial theorem of Clausius

R. Clausius, "Ueber einen auf die Wärme anwendbaren mechanischen Satz", Ann. Phys. 217 (1870), 124-130:
in a stationary motion the mean kinetic energy is equal to the mean virial, `-1/2 ∑ X_i · r_i`, where
`X_i` is the force on the particle `i` and `r_i` its position. -/

@[expose] public section

namespace Metropolis1953.Clausius1870

open Finset Filter Topology

variable {N D : ℕ}

/-- **The virial theorem.** For a motion with bounded positions `r` and velocities `v` under the
continuous forces `X`, the time average of twice the kinetic energy plus `∑ X_i · r_i` tends to zero. -/
theorem virial_theorem {m : ℝ} {r v X : ℝ → Fin N → Fin D → ℝ}
    (hr : ∀ t i k, HasDerivAt (fun t ↦ r t i k) (v t i k) t)
    (hv : ∀ t i k, HasDerivAt (fun t ↦ m * v t i k) (X t i k) t)
    (hX : ∀ i k, Continuous fun t ↦ X t i k)
    (hrb : ∃ K, ∀ t i k, |r t i k| ≤ K) (hvb : ∃ K, ∀ t i k, |v t i k| ≤ K) :
    Tendsto (fun T ↦ (∫ t in (0 : ℝ)..T,
        (2 * (m / 2 * ∑ i, ∑ k, v t i k ^ 2) + ∑ i, ∑ k, X t i k * r t i k)) / T) atTop (𝓝 0) := by
  sorry

end Metropolis1953.Clausius1870
