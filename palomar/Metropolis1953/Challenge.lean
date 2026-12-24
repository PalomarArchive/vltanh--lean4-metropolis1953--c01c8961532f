module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure

/-! # Metropolis, Rosenbluth, Rosenbluth, Teller and Teller 1953: the statements of record

N. Metropolis, A. W. Rosenbluth, M. N. Rosenbluth, A. H. Teller and E. Teller, "Equation of State
Calculations by Fast Computing Machines", J. Chem. Phys. 21 (1953), pp. 1087-1092,
<https://doi.org/10.1063/1.1699114>. The page numbers are those of the report LADC-1359 of Los
Alamos, which has the numbers of the equations of the journal. The main results of the paper, with
`sorry` proofs; this module imports only Mathlib.

## Conventions

* `Configuration D N L` are the configurations of `N` particles in a cube of side `L` with periodic
  boundary conditions, in dimension `D`; the paper has `D = 2`, and says that the extension to three
  dimensions is obvious (p. 3). `AddCircle L` is the circle of length `L`, and `volume` on it has
  the total mass `L`.
* The particles are numbered from `0` and moved one after another; `Fin.ofNat N n` is the particle
  `n mod N`. `randomNumbers D` is the law of the independent random numbers of all moves: `ξ`
  uniform in `(-1, 1)` for each coordinate, and `ξ₃` uniform in `(0, 1)`. A move is allowed when
  `ΔE ≤ 0` or `ξ₃ < exp (-ΔE / kT)`.
* `kT` is one number, the temperature times Boltzmann's constant.
* `μ.real B` is the measure of `B` as a real number, `μ[|B]` is the conditional probability,
  `∀ᵐ u ∂μ` means with probability one, and `B.indicator 1` is one on `B` and zero elsewhere.
* For real numbers Lean has `x / 0 = 0`. So `densityNearContact` is zero for `N = 0`.
* The cluster integrals `A_{i,k}` are normalized so that the diameter is `1`; particles have bonds
  as in Fig. 6, with the particles numbered from `0`.

## Differences from the printed text

* `C₄` has the factor `8 π⁴ / 135`. The paper prints `8 π³ / 135`, which does not give its value
  `3.38`. That value is measured, and `equation14` does not state it.
* The ratio `0.752` is `A₄,₆ / A₄,₅`, printed `A₄,₆ / A₄,₄` (`measured_ratio`).
* `canonical_limit` has the hypothesis that a system can stay in its state; without it the ensemble
  can oscillate. The hypothesis holds for moves on a finite lattice of positions, where the
  displacement zero has a positive probability. In the continuous square that probability is zero,
  and `convergence` does not use the hypothesis.
* `rigid_not_ergodic` contradicts, for large rigid spheres, the sentence "Since this is true of all
  particles we may reach any point in configuration space" (p. 7). `rigid_convergence` is the
  convergence for spheres that are small enough for the square, their number and the maximum
  displacement.
* `convergence` and `equation4` are for the continuous square; the paper argues for a finite number
  of states.
* The printed `A₃,₃` integrates over the positions of all three particles, for a unit area. Here one
  particle is at the origin, in all the cluster integrals.
* The paper derives (10) from the virial theorem of Clausius and the collisions of the spheres. In
  `equation10` the pressure is `kT` times the derivative of the logarithm of the configuration
  integral with respect to the area, and the density at the surface is for the area of the full ring
  in the Euclidean plane.
* `equation13` is in the limit of large systems, which the paper does not mention. The pressure in
  it, divided by `kT`, is the derivative of the limit of `log (Z / N!) / N`. -/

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

namespace Metropolis1953Challenge

open Finset MeasureTheory Filter Topology Metropolis1953

section Method

/-- **The method chooses configurations with the canonical probability** (pp. 7 and 8), for systems
with a finite number of states. The particles are moved in succession; `P i r s` is the a priori
probability of a move of the particle `i` from the state `r` to the state `s`. The matrices are
symmetric, a system can stay in its state, and the method is ergodic: every state can be reached
from every other one. Then the number of systems in the state `s` tends to the total number times
`exp (-E_s / kT) / ∑ exp (-E_t / kT)`. -/
theorem canonical_limit {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ} [NeZero N]
    {E : S → ℝ} {kT : ℝ} (hkT : 0 < kT) {P : Fin N → Matrix S S ℝ}
    (hP : ∀ i, P i ∈ Matrix.rowStochastic ℝ S)
    (hsymm : ∀ i, (P i).IsSymm) (hstay : ∀ i r, 0 < P i r r)
    (hergodic : ∀ r s, Relation.ReflTransGen (fun r s ↦ ∃ i, 0 < P i r s) r s)
    (ν₀ : S → ℝ) (s : S) :
    Tendsto (fun n ↦ ensemble E kT P ν₀ n s) atTop
      (𝓝 ((∑ t, ν₀ t) * (Real.exp (-E s / kT) / ∑ t, Real.exp (-E t / kT)))) := by
  sorry

variable {D N : ℕ} {L : ℝ} [Fact (0 < L)] [NeZero N]

/-- **The same for the particles in the periodic square** (pp. 6 to 8). The potential is any
measurable function of the distance that is bounded from below at bounded distances. After `n` moves
the probability of a set of configurations differs from its canonical probability by at most `C rⁿ`,
with `r < 1`, for every configuration at first and every set. -/
theorem convergence {V : ℝ → ℝ} (hV : Measurable V)
    (hbelow : ∀ R, BddBelow (V '' Set.Icc 0 R)) {kT α : ℝ} (hkT : 0 < kT) (hα : 0 < α) :
    ∃ C, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ (x₀ : Configuration D N L) (n : ℕ),
      ∀ B : Set (Configuration D N L), MeasurableSet B →
      |(randomNumbers D).real {u | run V kT α x₀ u n ∈ B} - canonicalAverage V kT (B.indicator 1)| ≤
        C * r ^ n := by
  sorry

/-- **Equation (4)** (p. 6): for each fixed property `F` that has a canonical average and each
configuration `x₀` at first, with probability one the mean of `F` over the configurations after the
moves, in which a configuration is counted again when a move is forbidden, tends to the canonical
average of `F`. The event of probability one may depend on `F` and `x₀`. -/
theorem equation4 {V : ℝ → ℝ} (hV : Measurable V)
    (hbelow : ∀ R, BddBelow (V '' Set.Icc 0 R)) {kT α : ℝ} (hkT : 0 < kT) (hα : 0 < α)
    {F : Configuration D N L → ℝ} (hF : Measurable F)
    (hFi : Integrable fun x : Configuration D N L ↦ F x * Real.exp (-energy V x / kT))
    (x₀ : Configuration D N L) :
    ∀ᵐ u ∂randomNumbers D,
      Tendsto (fun M : ℕ ↦ (∑ j ∈ Icc 1 M, F (run V kT α x₀ u j)) / M) atTop
        (𝓝 (canonicalAverage V kT F)) := by
  sorry

/-- **The method for small rigid spheres** (pp. 7 to 9): for every diameter up to some `δ > 0`,
which depends on the number of spheres, the square and the maximum displacement, the probabilities
after `n` moves tend to those of the canonical ensemble, in which all configurations without overlap
have the same probability density. -/
theorem rigid_convergence (hD : 0 < D) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ d₀ ≤ δ, ∃ C, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x₀ : Configuration D N L, NoOverlap d₀ x₀ →
      ∀ (n : ℕ) (B : Set (Configuration D N L)), MeasurableSet B →
        |(randomNumbers D).real {u | rigidRun d₀ α x₀ (fun m ↦ (u m).1) n ∈ B} -
          volume.real (B ∩ {x | NoOverlap d₀ x}) /
            volume.real {x : Configuration D N L | NoOverlap d₀ x}| ≤ C * r ^ n := by
  sorry

/-- **The method is not ergodic for all rigid spheres**, where the paper concludes, from the fact
that each particle can reach any point of the square, that the method reaches any point in
configuration space (p. 7). For three spheres of diameter `0.51` in the periodic unit square, and a
maximum displacement of at most `0.1`, there are a configuration and an open set of configurations
without overlap which the method never reaches from it, even if configurations that differ by an
interchange of the spheres are the same. -/
theorem rigid_not_ergodic {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1 / 10) :
    ∃ x₀ : Configuration 2 3 1, NoOverlap (51 / 100) x₀ ∧
      ∃ U : Set (Configuration 2 3 1), IsOpen U ∧ U.Nonempty ∧ (∀ x ∈ U, NoOverlap (51 / 100) x) ∧
        ∀ (σ : Equiv.Perm (Fin 3)) (ξ : ℕ → Fin 2 → ℝ), (∀ m k, |ξ m k| ≤ 1) →
          ∀ n, rigidRun (51 / 100) α x₀ ξ n ∘ σ ∉ U := by
  sorry

end Method

section Rigid

/-- **Equation (10)** (p. 10), the equation of state of `N` rigid spheres of diameter `d₀` in a
periodic square of area `A`, when the configurations without overlap have a positive volume: the
average density of the other particles near the surface of a particle has a limit `n` at the
surface, and the pressure `P = kT d(log Z) / dA` satisfies `P A = N kT (1 + π d₀² n / 2)`. In
`densityNearContact` the pairs are counted by their distance in the periodic square, and their
number is divided by the area of the full ring in the Euclidean plane, also when a part of the ring
lies outside the square. For `N = 0` there is no surface; the density is zero by the convention
`x / 0 = 0`, and the pressure is zero. -/
theorem equation10 {N : ℕ} {d₀ A : ℝ} (hd : 0 < d₀) (hA : 0 < A)
    (hZ : 0 < configurationIntegral N d₀ √A) (kT : ℝ) :
    ∃ n, Tendsto (densityNearContact N d₀ √A) (𝓝[>] 0) (𝓝 n) ∧
      HasDerivAt (fun A ↦ kT * Real.log (configurationIntegral N d₀ √A))
        (N * kT / A * (1 + Real.pi * d₀ ^ 2 * n / 2)) A := by
  sorry

/-- **Equation (13)** (p. 14), the virial expansion, in the limit of large systems. For `N` rigid
spheres of diameter `d₀` in a periodic square with the area `a` per particle, `log (Z / N!) / N`
tends to `F (a)`; the derivative `P (a)` of `F` is the pressure divided by `kT`, and with
`A₀ / A = (√3 / 2) d₀² / a`,
`P A / N kT - 1 = C₁ (A₀ / A) + C₂ (A₀ / A)² + C₃ (A₀ / A)³ + C₄ (A₀ / A)⁴ + O (A₀ / A)⁵`. -/
theorem equation13 {d₀ : ℝ} (hd : 0 < d₀) :
    ∃ a₀ > 0, ∃ F P : ℝ → ℝ,
      (∀ a > a₀, Tendsto (fun N : ℕ ↦
        Real.log (configurationIntegral N d₀ √(N * a) / N.factorial) / N) atTop (𝓝 (F a))) ∧
      (∀ a > a₀, HasDerivAt F (P a) a) ∧
      ∃ K, ∀ a > a₀, ∀ x, x = √3 / 2 * d₀ ^ 2 / a →
        |P a * a - 1 - (C₁ * x + C₂ * x ^ 2 + C₃ * x ^ 3 + C₄ * x ^ 4)| ≤ K * x ^ 5 := by
  sorry

/-- **The cluster integrals of three and four particles in closed form** (pp. 14 and 15), for the
triangle, the square, the square with a diagonal and the square with both diagonals. The paper
calculated the first three algebraically and measured the last one, and prints none of these values.
-/
theorem closed_forms :
    A33 = 1 - 3 * √3 / (4 * Real.pi) ∧ A44 = 1 - 16 / (3 * Real.pi ^ 2) ∧
      A45 = 1 - √3 / Real.pi - 5 / (6 * Real.pi ^ 2) ∧
      A46 = 1 - 3 * √3 / (2 * Real.pi) + 1 / Real.pi ^ 2 := by
  sorry

/-- **The measured ratio** (p. 15): `0.752 (± 0.002)` is `A₄,₆ / A₄,₅`. The paper prints it as
`A₄,₆ / A₄,₄`, which is less than `0.6`. -/
theorem measured_ratio : |A46 / A45 - 0.752| < 0.002 ∧ A46 / A44 < 0.6 := by
  sorry

/-- **Equation (14)** (p. 15), the first three coefficients. The paper's third coefficient, `3.179`,
comes from the measured ratio; the exact one differs from it by less than `0.004`. -/
theorem equation14 :
    |C₁ - 1.813799| < 0.0000005 ∧ |C₂ - 2.57269| < 0.000005 ∧ |C₃ - 3.179| < 0.004 := by
  sorry

end Rigid

end Metropolis1953Challenge
