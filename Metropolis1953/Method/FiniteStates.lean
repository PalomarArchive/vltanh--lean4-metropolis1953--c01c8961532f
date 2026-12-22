module

public import Metropolis1953.Defs

/-! # Section II: the proof that the method chooses configurations with the canonical probability

For simplicity the paper supposes that a system has a finite number of states (p. 7). An ensemble of
systems is moved; `ν r` is the number of systems in the state `r`, and `P r s` the a priori probability
that a move carries a system from `r` to `s`. -/

@[expose] public section

namespace Metropolis1953

open Finset Filter Topology

variable {S : Type*} [Fintype S] [DecidableEq S] {E : S → ℝ} {kT : ℝ}

/-- **Equation (5)** (`eq:5`), p. 8: for two states with `E s ≤ E r`, the net number of systems that move
from `s` to `r` is `P_rs (ν_s exp (-(E_r - E_s) / kT) - ν_r)`. -/
theorem equation5 {P : Matrix S S ℝ} {r s : S} (hrs : r ≠ s) (hP : P r s = P s r) (hE : E s ≤ E r)
    (ν : S → ℝ) :
    ν s * transition E kT P s r - ν r * transition E kT P r s =
      P r s * (ν s * Real.exp (-(E r - E s) / kT) - ν r) := by
  sorry

/-- **Equation (6)** (`eq:6`), p. 8: between any two states `r` and `s` with
`ν_r / ν_s > exp (-E_r / kT) / exp (-E_s / kT)`, on the average more systems move from `r` to `s` than
from `s` to `r`. -/
theorem equation6 {P : Matrix S S ℝ} {r s : S} (hP : P r s = P s r) (hpos : 0 < P r s)
    {ν : S → ℝ} (hν : 0 < ν s)
    (h : Real.exp (-E r / kT) / Real.exp (-E s / kT) < ν r / ν s) :
    ν s * transition E kT P s r < ν r * transition E kT P r s := by
  sorry

/-- The canonical ensemble is stationary: the same number of systems moves in both directions between any
two states (`II:canonical`). -/
theorem canonical_balance {P : Matrix S S ℝ} (hP : P.IsSymm) (r s : S) :
    Real.exp (-E s / kT) * transition E kT P s r = Real.exp (-E r / kT) * transition E kT P r s := by
  sorry

variable {N : ℕ} [NeZero N]

/-- **The ensemble approaches the canonical distribution** (`II:canonical`), pp. 7 and 8. The a priori
probabilities are symmetric, a system can stay in its state, and the method is ergodic: every state can
be reached from every other one. Then the number of systems in the state `s` tends to the total number
times `exp (-E_s / kT) / ∑ exp (-E_t / kT)`, whatever the ensemble was at first. -/
theorem canonical_limit (hkT : 0 < kT) {P : Fin N → Matrix S S ℝ}
    (hP : ∀ i, P i ∈ Matrix.rowStochastic ℝ S) (hsymm : ∀ i, (P i).IsSymm)
    (hstay : ∀ i r, 0 < P i r r)
    (hergodic : ∀ r s, Relation.ReflTransGen (fun r s ↦ ∃ i, 0 < P i r s) r s) (ν₀ : S → ℝ) (s : S) :
    Tendsto (fun n ↦ ensemble E kT P ν₀ n s) atTop
      (𝓝 ((∑ t, ν₀ t) * (Real.exp (-E s / kT) / ∑ t, Real.exp (-E t / kT)))) := by
  sorry

/-- The hypothesis that a system can stay in its state is needed (`II:canonical`): with two states of the
same energy and moves that always change the state, equations (5) and (6) hold and the method is ergodic,
but the ensemble oscillates. In the paper's game the square of the possible displacements contains the
old position. -/
theorem canonical_limit_needs_stay :
    ∃ P : Fin 1 → Matrix Bool Bool ℝ, (∀ i, P i ∈ Matrix.rowStochastic ℝ Bool) ∧
      (∀ i, (P i).IsSymm) ∧
      (∀ r s, Relation.ReflTransGen (fun r s ↦ ∃ i, 0 < P i r s) r s) ∧
      ∃ ν₀ : Bool → ℝ, ∀ s, ¬ ∃ l, Tendsto (fun n ↦ ensemble (fun _ ↦ 0) 1 P ν₀ n s) atTop (𝓝 l) := by
  sorry

/-- **A forbidden move counts the old configuration again** (`II:recount`), p. 8. If only the
configurations after allowed moves were counted, a state `s` of the canonical ensemble would be counted
with the frequency `exp (-E_s / kT)` times the chance that a move out of `s` is allowed. -/
theorem recount {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (hsymm : P.IsSymm) (s : S) :
    ∑ r, Real.exp (-E r / kT) * (P r s * allowed E kT r s) =
      Real.exp (-E s / kT) * (1 - ∑ t, P s t * (1 - allowed E kT s t)) := by
  sorry

/-- The frequencies of `recount` are not canonical (`II:recount`): a state `s` from which a move can
increase the energy is counted too rarely compared with a state `r` of the highest energy. -/
theorem recount_lt (hkT : 0 < kT) {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hsymm : P.IsSymm) {r s t : S} (hr : ∀ q, E q ≤ E r) (hst : E s < E t) (hpos : 0 < P s t) :
    (∑ q, Real.exp (-E q / kT) * (P q s * allowed E kT q s)) /
        ∑ q, Real.exp (-E q / kT) * (P q r * allowed E kT q r) <
      Real.exp (-E s / kT) / Real.exp (-E r / kT) := by
  sorry

section Lattice

variable {D m : ℕ} [NeZero m]

/-- The a priori probabilities of a move of the particle `i` when the coordinates are multiples of a
smallest step, as in a machine with a finite number of digits: each coordinate of the particle changes by
one of the numbers `-a, …, a` of steps, all with the same probability. There are `m` steps on a side of
the periodic square. -/
noncomputable def latticeMove (a : ℕ) (i : Fin N) :
    Matrix (Fin N → Fin D → ZMod m) (Fin N → Fin D → ZMod m) ℝ :=
  Matrix.of fun r s ↦ (#{z : Fin D → Set.Icc (-a : ℤ) a |
    Function.update r i (fun k ↦ r i k + (z k : ℤ)) = s} : ℝ) / (2 * a + 1) ^ D

/-- **The method on a lattice of positions** (`II:canonical`, `II:reach`): the a priori probabilities are
symmetric, a particle can stay, and it reaches any other point in a finite number of moves (p. 7). For
every energy the numbers of the systems in the states tend to those of the canonical ensemble. -/
theorem lattice_canonical_limit (hkT : 0 < kT) {a : ℕ} (ha : 0 < a)
    (E : (Fin N → Fin D → ZMod m) → ℝ) (ν₀ : (Fin N → Fin D → ZMod m) → ℝ)
    (s : Fin N → Fin D → ZMod m) :
    Tendsto (fun n ↦ ensemble E kT (latticeMove a) ν₀ n s) atTop
      (𝓝 ((∑ t, ν₀ t) * (Real.exp (-E s / kT) / ∑ t, Real.exp (-E t / kT)))) := by
  sorry

end Lattice

end Metropolis1953
