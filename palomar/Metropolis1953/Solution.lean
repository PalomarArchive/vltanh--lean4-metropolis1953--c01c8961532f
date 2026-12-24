module

public import Metropolis1953.EquationOfState.Canonical
public import Metropolis1953.Method.Convergence
public import Metropolis1953.Method.FiniteStates
public import Metropolis1953.Method.RigidConvergence
public import Metropolis1953.Method.RigidSpheres
public import Metropolis1953.VirialExpansion.CompleteDiagram
public import Metropolis1953.VirialExpansion.Equation13

/-! # Metropolis et al. 1953: the proofs of the statements of record

Each theorem of `Metropolis1953.Challenge`, word for word, with its proof from the paper's library.
The two modules have the same definitions, those of `Metropolis1953.Defs`. -/

@[expose] public section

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
      (𝓝 ((∑ t, ν₀ t) * (Real.exp (-E s / kT) / ∑ t, Real.exp (-E t / kT)))) :=
  Metropolis1953.canonical_limit hkT hP hsymm hstay hergodic ν₀ s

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
        C * r ^ n :=
  Metropolis1953.convergence hV hbelow hkT hα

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
        (𝓝 (canonicalAverage V kT F)) :=
  Metropolis1953.equation4 hV hbelow hkT hα hF hFi x₀

/-- **The method for small rigid spheres** (pp. 7 to 9): for every diameter up to some `δ > 0`,
which depends on the number of spheres, the square and the maximum displacement, the probabilities
after `n` moves tend to those of the canonical ensemble, in which all configurations without overlap
have the same probability density. -/
theorem rigid_convergence (hD : 0 < D) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ d₀ ≤ δ, ∃ C, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x₀ : Configuration D N L, NoOverlap d₀ x₀ →
      ∀ (n : ℕ) (B : Set (Configuration D N L)), MeasurableSet B →
        |(randomNumbers D).real {u | rigidRun d₀ α x₀ (fun m ↦ (u m).1) n ∈ B} -
          volume.real (B ∩ {x | NoOverlap d₀ x}) /
            volume.real {x : Configuration D N L | NoOverlap d₀ x}| ≤ C * r ^ n :=
  Metropolis1953.rigid_convergence hD hα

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
          ∀ n, rigidRun (51 / 100) α x₀ ξ n ∘ σ ∉ U :=
  Metropolis1953.rigid_not_ergodic hα hα'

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
        (N * kT / A * (1 + Real.pi * d₀ ^ 2 * n / 2)) A :=
  Metropolis1953.equation10 hd hA hZ kT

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
        |P a * a - 1 - (C₁ * x + C₂ * x ^ 2 + C₃ * x ^ 3 + C₄ * x ^ 4)| ≤ K * x ^ 5 :=
  Metropolis1953.equation13 hd

/-- **The cluster integrals of three and four particles in closed form** (pp. 14 and 15), for the
triangle, the square, the square with a diagonal and the square with both diagonals. The paper
calculated the first three algebraically and measured the last one, and prints none of these values.
-/
theorem closed_forms :
    A33 = 1 - 3 * √3 / (4 * Real.pi) ∧ A44 = 1 - 16 / (3 * Real.pi ^ 2) ∧
      A45 = 1 - √3 / Real.pi - 5 / (6 * Real.pi ^ 2) ∧
      A46 = 1 - 3 * √3 / (2 * Real.pi) + 1 / Real.pi ^ 2 :=
  ⟨A33_eq, A44_eq, A45_eq, A46_eq⟩

/-- **The measured ratio** (p. 15): `0.752 (± 0.002)` is `A₄,₆ / A₄,₅`. The paper prints it as
`A₄,₆ / A₄,₄`, which is less than `0.6`. -/
theorem measured_ratio : |A46 / A45 - 0.752| < 0.002 ∧ A46 / A44 < 0.6 :=
  Metropolis1953.measured_ratio

/-- **Equation (14)** (p. 15), the first three coefficients. The paper's third coefficient, `3.179`,
comes from the measured ratio; the exact one differs from it by less than `0.004`. -/
theorem equation14 :
    |C₁ - 1.813799| < 0.0000005 ∧ |C₂ - 2.57269| < 0.000005 ∧ |C₃ - 3.179| < 0.004 :=
  ⟨Metropolis1953.equation14.1, Metropolis1953.equation14.2, equation14_C₃_exact⟩

end Rigid

end Metropolis1953Challenge
