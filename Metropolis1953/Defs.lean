module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Metropolis1953/Challenge.lean`. This module imports exactly what the Challenge imports, all
of it from Mathlib. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Metropolis1953

open Finset MeasureTheory ProbabilityTheory

section Finite

variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}

/-- The probability that a move from the state `r` to the state `s` is allowed: one if it does not
increase the energy, and `exp (-ΔE / kT)` otherwise (Section II, p. 6). -/
noncomputable def allowed (E : S → ℝ) (kT : ℝ) (r s : S) : ℝ :=
  if E s ≤ E r then 1 else Real.exp (-(E s - E r) / kT)

/-- The probability that a move carries a system from the state `r` to the state `s`, for the a
priori probabilities `P`. When the move is forbidden the system stays in its state. -/
noncomputable def transition (E : S → ℝ) (kT : ℝ) (P : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun r s ↦
    P r s * allowed E kT r s + if r = s then ∑ t, P r t * (1 - allowed E kT r t) else 0

/-- The mean number of systems of an ensemble in each state after `n` moves, when there are `ν₀ r`
systems in the state `r` at first. The particles `0, …, N - 1` are moved in succession, again and
again; `P i` has the a priori probabilities of the moves of the particle `i`. -/
noncomputable def ensemble [NeZero N] (E : S → ℝ) (kT : ℝ) (P : Fin N → Matrix S S ℝ) (ν₀ : S → ℝ) :
    ℕ → S → ℝ
  | 0 => ν₀
  | n + 1 => Matrix.vecMul (ensemble E kT P ν₀ n) (transition E kT (P (Fin.ofNat N n)))

end Finite

section Periodic

variable {D N : ℕ} {L : ℝ}

/-- The configurations of `N` particles in a periodic cube of side `L` in dimension `D`: a square
for `D = 2`. -/
abbrev Configuration (D N : ℕ) (L : ℝ) := Fin N → Fin D → AddCircle L

/-- The minimum distance `d_AB` between two particles: the shortest distance between one of them and
the periodic images of the other (Section II, p. 3). The norm on `AddCircle L` is the distance to
the nearest multiple of `L`. -/
noncomputable def minDist (a b : Fin D → AddCircle L) : ℝ := √(∑ k, ‖a k - b k‖ ^ 2)

/-- Equation (1): the potential energy `E = 1/2 ∑_{i ≠ j} V (d_ij)`. -/
noncomputable def energy (V : ℝ → ℝ) (x : Configuration D N L) : ℝ :=
  1 / 2 * ∑ i, ∑ j with j ≠ i, V (minDist (x i) (x j))

/-- The canonical average of `F`, equation (2) after the integration over the momenta. -/
noncomputable def canonicalAverage [Fact (0 < L)] (V : ℝ → ℝ) (kT : ℝ)
    (F : Configuration D N L → ℝ) : ℝ :=
  (∫ x, F x * Real.exp (-energy V x / kT)) / ∫ x : Configuration D N L, Real.exp (-energy V x / kT)

/-- The law of the random numbers of one move: `ξ` uniform in `(-1, 1)` for each coordinate, and the
number `ξ₃`, uniform in `(0, 1)`, that decides whether the move is allowed. -/
noncomputable def moveNumbers (D : ℕ) : Measure ((Fin D → ℝ) × ℝ) :=
  (Measure.pi fun _ ↦ volume[|Set.Ioo (-1 : ℝ) 1]).prod volume[|Set.Ioo (0 : ℝ) 1]

/-- The law of the random numbers of all the moves, which are independent. -/
noncomputable def randomNumbers (D : ℕ) : Measure (ℕ → (Fin D → ℝ) × ℝ) :=
  Measure.infinitePi fun _ ↦ moveNumbers D

/-- Equation (3): the particle `i` is displaced by `α ξ`. -/
noncomputable def displaced (α : ℝ) (i : Fin N) (x : Configuration D N L) (ξ : Fin D → ℝ) :
    Configuration D N L :=
  Function.update x i fun k ↦ x i k + (α * ξ k : ℝ)

open scoped Classical in
/-- A move of the particle `i` (Section II, p. 6): the displacement (3) is allowed if it does not
increase the energy, or if `ξ₃ < exp (-ΔE / kT)`; otherwise the particle returns to its old
position. -/
noncomputable def move (V : ℝ → ℝ) (kT α : ℝ) (i : Fin N) (x : Configuration D N L)
    (u : (Fin D → ℝ) × ℝ) : Configuration D N L :=
  if energy V (displaced α i x u.1) ≤ energy V x ∨
      u.2 < Real.exp (-(energy V (displaced α i x u.1) - energy V x) / kT)
    then displaced α i x u.1 else x

/-- The configuration after `n` moves from the configuration `x₀`, with the random numbers `u`. The
particles are moved in succession. -/
noncomputable def run [NeZero N] (V : ℝ → ℝ) (kT α : ℝ) (x₀ : Configuration D N L)
    (u : ℕ → (Fin D → ℝ) × ℝ) : ℕ → Configuration D N L
  | 0 => x₀
  | n + 1 => move V kT α (Fin.ofNat N n) (run V kT α x₀ u n) (u n)

/-- No two rigid spheres of diameter `d₀` overlap. -/
def NoOverlap (d₀ : ℝ) (x : Configuration D N L) : Prop := ∀ i j, i ≠ j → d₀ ≤ minDist (x i) (x j)

open scoped Classical in
/-- The configuration of rigid spheres after `n` moves: a sphere that overlaps another one after its
displacement returns to its old position (Section II, pp. 8 and 9). -/
noncomputable def rigidRun [NeZero N] (d₀ α : ℝ) (x₀ : Configuration D N L) (ξ : ℕ → Fin D → ℝ) :
    ℕ → Configuration D N L
  | 0 => x₀
  | n + 1 =>
    if NoOverlap d₀ (displaced α (Fin.ofNat N n) (rigidRun d₀ α x₀ ξ n) (ξ n))
      then displaced α (Fin.ofNat N n) (rigidRun d₀ α x₀ ξ n) (ξ n) else rigidRun d₀ α x₀ ξ n

end Periodic

section Rigid

/-- The configurations, in the square `[0, L)²` with periodic boundary conditions, of `N` rigid
spheres of diameter `d₀` that do not overlap. -/
def allowedRegion (N : ℕ) (d₀ L : ℝ) : Set (Fin N → Fin 2 → ℝ) :=
  {x | (∀ i k, x i k ∈ Set.Ico 0 L) ∧ NoOverlap d₀ fun i k ↦ (x i k : AddCircle L)}

/-- The configuration integral `∫ exp (-E / kT) d^{2N} q` of `N` rigid spheres of diameter `d₀` in
the periodic square of side `L`: the volume of the configurations without overlap. -/
noncomputable def configurationIntegral (N : ℕ) (d₀ L : ℝ) : ℝ := volume.real (allowedRegion N d₀ L)

open scoped Classical in
/-- The average density of the other particles at a distance between `d₀` and `d₀ + ε` from a
particle: the canonical average of the number of these ordered pairs, divided by `N` and by the area
of the ring. The pairs are counted by their distance `minDist` in the periodic square. The area is
that of the full ring in the Euclidean plane, `π (d₀ + ε)² - π d₀²`. For `d₀ + ε ≤ L / 2` the
positions at these distances in the periodic square have the same area; beyond `L / 2` they have a
smaller one, which is not used here. For `N = 0` the density is zero, by `x / 0 = 0`. -/
noncomputable def densityNearContact (N : ℕ) (d₀ L ε : ℝ) : ℝ :=
  (∫ x in allowedRegion N d₀ L, (#{p : Fin N × Fin N | p.1 ≠ p.2 ∧
      minDist (fun k ↦ (x p.1 k : AddCircle L)) (fun k ↦ (x p.2 k : AddCircle L)) < d₀ + ε} : ℝ)) /
    configurationIntegral N d₀ L / (N * (Real.pi * (d₀ + ε) ^ 2 - Real.pi * d₀ ^ 2))

/-- The cluster integral of `n + 1` particles with the given bonds (Section V, p. 14), where two
particles have a bond if their distance is less than the diameter `1`: the volume of the positions
of the particles `1, …, n` for which the bonds are established, with the particle `0` at the origin,
divided by `πⁿ`. The paper writes the integral over the positions of all the particles (p. 14); one
of them has to be fixed for this normalization. -/
noncomputable def bondedVolume (n : ℕ) (bonds : List (Fin (n + 1) × Fin (n + 1))) : ℝ :=
  volume.real {y : Fin n → Fin 2 → ℝ | ∀ b ∈ bonds,
    √(∑ k, ((Fin.cons 0 y : Fin (n + 1) → Fin 2 → ℝ) b.1 k -
      (Fin.cons 0 y : Fin (n + 1) → Fin 2 → ℝ) b.2 k) ^ 2) < 1} / Real.pi ^ n

/-- The triangle. -/
noncomputable def A33 : ℝ := bondedVolume 2 [(0, 1), (1, 2), (2, 0)]

/-- The square (Fig. 6; the points are numbered around the square). -/
noncomputable def A44 : ℝ := bondedVolume 3 [(0, 1), (1, 2), (2, 3), (3, 0)]

/-- The square with a diagonal. -/
noncomputable def A45 : ℝ := bondedVolume 3 [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]

/-- The square with both diagonals. -/
noncomputable def A46 : ℝ := bondedVolume 3 [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)]

/-- The bonds of the pentagon of Fig. 6, numbered clockwise from the top. -/
def pentagon : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

/-- The bonds of the second diagram with six bonds of Fig. 6: the points `0` and `2` are bound to
the three others. -/
def threePaths : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (4, 2)]

/-- The sum over the diagrams with five particles in the bracket of `C₄`, equation (13):
`12 A₅,₅ - 60 A'₅,₆ - 10 A''₅,₆ + 30 A'₅,₇ + 60 A''₅,₇ + 10 A'''₅,₇ - 30 A'₅,₈ - 15 A''₅,₈ + 10 A₅,₉
- A₅,₁₀`, with the diagrams of Fig. 6. -/
noncomputable def fiveParticleSum : ℝ :=
  12 * bondedVolume 4 pentagon - 60 * bondedVolume 4 ((4, 2) :: pentagon)
    - 10 * bondedVolume 4 threePaths + 30 * bondedVolume 4 ((0, 3) :: (4, 2) :: pentagon)
    + 60 * bondedVolume 4 ((0, 3) :: (0, 2) :: pentagon)
    + 10 * bondedVolume 4 ((0, 2) :: threePaths)
    - 30 * bondedVolume 4 ((0, 3) :: (0, 2) :: (4, 2) :: pentagon)
    - 15 * bondedVolume 4 ((4, 1) :: (0, 3) :: (0, 2) :: pentagon)
    + 10 * bondedVolume 4 ((4, 1) :: (0, 3) :: (0, 2) :: (4, 2) :: pentagon)
    - bondedVolume 4 ((4, 1) :: (0, 3) :: (0, 2) :: (4, 2) :: (1, 3) :: pentagon)

/-- The coefficient `C₁` of equation (13). -/
noncomputable def C₁ : ℝ := Real.pi / √3

/-- The coefficient `C₂` of equation (13). -/
noncomputable def C₂ : ℝ := 4 * Real.pi ^ 2 * A33 / 9

/-- The coefficient `C₃` of equation (13). -/
noncomputable def C₃ : ℝ := Real.pi ^ 3 * (6 * A45 - 3 * A44 - A46) / 3 ^ (3 / 2 : ℝ)

/-- The coefficient `C₄` of equation (13), with the factor `8 π⁴ / 135`, where the paper prints
`8 π³ / 135`. -/
noncomputable def C₄ : ℝ := 8 * Real.pi ^ 4 / 135 * fiveParticleSum

end Rigid

end Metropolis1953

-- END SHARED DEFINITIONS
