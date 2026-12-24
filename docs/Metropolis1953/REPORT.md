# Audit of the paper and the formalization

Paper: N. Metropolis, A. W. Rosenbluth, M. N. Rosenbluth, A. H. Teller and E. Teller, *Equation of State
Calculations by Fast Computing Machines*, J. Chem. Phys. 21 (1953), 1087–1092,
<https://doi.org/10.1063/1.1699114>. The audit was made against the scan of the Los Alamos report
LADC-1359, <https://www.osti.gov/servlets/purl/4390578>, whose page numbers are used here, and the
printed pages of the journal, which have the formulas and numbers discussed below in the same form,
except for the subscripts of (5) and (6) (E10). There is no TeX source. The paper numbers its displayed
equations (1) to (14) and has no numbered theorem, so the claims of its text have labels of this
formalization, `section:keyword` (Section 8).

Status of the formalization:

- Every claim of the paper that has a precise statement is stated and proved, in Section 8 with its Lean
  name, except the claim on the size of the terms after `C₄`, which is open (E8).
- The two results that the paper takes from elsewhere, the virial theorem of Clausius and the virial
  expansion of Mayer and Mayer, are proved (Section 2). One theorem has a step of the paper as a
  hypothesis: [`RigidMotion.equation10`](../../Metropolis1953/EquationOfState/Virial.lean#L230) supposes that the mean force (8) holds over a long time for the
  motion (Section 6).
- The claims that are false as printed are proved in the closest correct form: the ergodicity of the
  method for rigid spheres (E1), its convergence from the properties that the paper uses (E2), the signs in
  the virial theorem (E3), and the numbers and factors of E4 to E7 and E9. The value of `C₄` (E8) is not
  proved.
- `lake build` succeeds. The only `sorry`s are those of the Challenge, by design, and there is no
  `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration depends only on
  [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). Comparator accepts the Solution against the Challenge.
- Where the paper gives an argument, the formal proof follows it, except at the steps listed in Section 7.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | The method is not ergodic for all rigid spheres (E1). The signs of the forces in equation (7) and before (9) are reversed (E3). In (13) the factor of `C₄` has `π³` for `π⁴` (E6). The measured ratio of cluster integrals is named wrongly (E7) |
| Open | That the terms after `C₄` are smaller than the statistical error for `A / A₀ > 2.5`: an estimate from the coefficients up to the tenth is above it near `2.5` (E8) |
| Gaps | Ergodicity and equation (6) do not give the approach to the canonical distribution (E2). The argument is for finitely many states and for one kind of move at a time; the configurations are a continuum, and the particles are moved in a fixed order (Section 7) |
| Missing hypotheses | For the approach to the canonical distribution, with finitely many states, a property such as that a system can stay in its state (E2); rigid spheres must be small enough for the square, their number and the maximum displacement (E1); the canonical averages must exist (Section 4) |
| Redundant hypotheses | Section 5 |
| Use of cited results | Each is used correctly, up to the misprints of E3 and E6 (Section 2) |
| Numbers and misprints | The constant in (11) (E4), the count of pairs in Fig. 5 (E5), an entry of Table I (E9), E10, and the measured `C₄`, which is 6.4 per cent too small with a stated error of about 5 per cent (E8) |

The equation of state (10) and the conclusions that the paper draws from its calculations do not depend
on any of these errors. E1 limits the method: for rigid spheres the averages along the moves need not be
those of the canonical ensemble for every property.

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| The virial theorem: over a long time the mean of `∑ X_i · r_i` is `-2 E_kin` when the motion is bounded | p. 9, named without a reference | Clausius 1870 | [`Clausius1870.virial_theorem`](../../Metropolis1953/External/Clausius1870/VirialTheorem.lean#L23) | the derivative of `∑ m v_i · r_i`, a bounded quantity, has the mean zero |
| The virial expansion: the coefficients are integrals over irreducible diagrams | p. 13, equation (13) | Mayer and Mayer 1940, pp. 277–291 | [`Mayer1940.virial_expansion`](../../Metropolis1953/External/Mayer1940/RigidDisks.lean#L149) | package [`ClusterExpansion`](https://github.com/vltanh/lean4-cluster-expansion): the sum over connected graphs is bounded by the sum over trees, connected graphs are decomposed at their cut vertices, and the canonical ensemble is compared with the grand canonical one |

Mayer and Mayer replace the logarithm of a sum by the logarithm of its largest term. They say that this is
rigorous only for positive cluster integrals (their p. 282), use it without that restriction (p. 283), and
give in their Appendix AXI another method, of Kahn and Uhlenbeck and of Born and Fuchs, that does not need
it. For rigid spheres the signs of the cluster integrals alternate, so the theorem is proved by the later
arguments that the package names.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The momenta separate from the positions in the canonical average | p. 4 | [`canonicalAverage_eq_phaseSpace`](../../Metropolis1953/Method/Energy.lean#L153) |
| The velocities of the canonical ensemble have Maxwell's distribution, which is isotropic, and the mean kinetic energy in the plane is `N kT` | pp. 9–10 | [`phaseAverage_momentum`](../../Metropolis1953/Method/Maxwell.lean#L113), [`phaseAverage_rotation`](../../Metropolis1953/Method/Maxwell.lean#L163), [`phaseAverage_kineticEnergy`](../../Metropolis1953/Method/Maxwell.lean#L238) |
| Averages over independent random points converge | p. 5 | [`naive_method`](../../Metropolis1953/Method/NaiveMonteCarlo.lean#L74), from Mathlib's strong law of large numbers |
| The area common to two circles | p. 14, for the integrals "calculated algebraically" | [`DiscIntersection.volume_ball_inter_ball`](../../Metropolis1953/Basic/DiscIntersection.lean#L152) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| The virial theorem | (7) | correct, with the signs of both virials reversed (E3) |
| Mayer and Mayer 1940 | (13) | correct, except for the factor of `C₄` (E6). The factors of the diagrams of five particles, 12, 70, 100, 45, 10 and 1 for the number of bonds from five to ten, are the numbers of the irreducible graphs ([`fiveParticle_diagrams`](../../Metropolis1953/VirialExpansion/Diagrams.lean#L391)) |
| Wood 1952 | p. 12, the free volume theory | the note treats spheres in space; the column `X₂` of Table I is the analogue in the plane, `1 / (√(A / A₀) - 1)`, which the paper does not print ([`table_freeVolume`](../../Metropolis1953/Calculation/Table.lean#L176)) |

The other names in the footnotes, of people (p. 5) and of the process for the random numbers (p. 6), are
not used in arguments.

## 3. Errors and gaps in the paper

### E1. Section II, p. 7: the ergodicity of the method

"Since a particle is allowed to move to any point within a square of side `2α` with a finite
probability, it is clear that a large enough number of moves will enable it to reach any point in the
complete square. Since this is true of all particles we may reach any point in configuration space.
Hence, the method is ergodic."

The sentence is about the method for an arbitrary potential. The paper applies the method to rigid spheres
as the case in which `ΔE` is zero or infinity (pp. 8 and 9), without another argument for the ergodicity.
It allows any configuration at first (p. 5) and any `α` (p. 6), and does not restrict the density (p. 3).

This holds for a potential with finite values ([`reach`](../../Metropolis1953/Method/Moves.lean#L469), [`latticeMove_ergodic`](../../Metropolis1953/Method/FiniteStates.lean#L618)). For rigid spheres a move
that leads to an overlap is forbidden, and the conclusion can fail. Three spheres of diameter `0.51` in
the unit square with periodic boundaries, moved by at most `0.1`, never reach an open set of the
configurations without overlap, even if spheres are interchanged ([`rigid_not_ergodic`](../../Metropolis1953/Method/RigidSpheres.lean#L348)). Two spheres always
differ in each coordinate by more than `0.1`, since `0.51² > 0.5² + 0.1²`. So the cyclic orders of the
three spheres in the two directions never change, and configurations exist in which these orders agree
and in which they are opposite.

The example needs a small `α`. The two spheres differ in each coordinate by at least
`√(d₀² - 1/4) = 0.1005`, so a sphere can pass another one only in a move longer than `0.2010`. The mirror
image of a configuration has the same distances and the opposite relation of the two orders, so this
example does not show a wrong average for a function of the distances, such as the numbers of pairs `N_m`
that the paper computes. It does for other functions, such as the indicator of the set that is not
reached.

The method converges for spheres that are small enough for the square, their number and the maximum
displacement ([`rigid_convergence`](../../Metropolis1953/Method/RigidConvergence.lean#L207)). For the 224 spheres of the paper's calculations the question is open at its
densities; Section 10 has what is known about it.

### E2. Section II, pp. 7–8: the approach to the canonical distribution

After (6) the paper concludes: "These two facts mean that our ensemble must approach the canonical
distribution." The facts are the ergodicity and the direction of the net flow between two states. They are not
sufficient. For two states of the same energy and a move that always changes the state, the method is
ergodic and (5) and (6) hold, but the ensemble oscillates ([`canonical_limit_needs_stay`](../../Metropolis1953/Method/FiniteStates.lean#L424)).

If a system can also stay in its state with a positive probability, the conclusion is true for finitely many
states ([`canonical_limit`](../../Metropolis1953/Method/FiniteStates.lean#L364)), but not by (6) alone: that the flow between any two states has the right
direction does not bound what a state receives from all the others together. The proof here measures the
deviation from the canonical distribution by one number that no move increases (Section 7).

When the positions are a finite lattice, the displacement zero is one of finitely many, and has a positive
probability. With displacements of at least one step every configuration can be reached, so the ensemble
tends to the canonical one ([`latticeMove_ergodic`](../../Metropolis1953/Method/FiniteStates.lean#L618), [`lattice_canonical_limit`](../../Metropolis1953/Method/FiniteStates.lean#L629)). In
the continuous square the displacement zero has the probability zero, and if the energy is constant every
move is allowed, so a system stays in its state with the probability zero. The convergence there
([`convergence`](../../Metropolis1953/Method/Convergence.lean#L204)) has a separate argument, with Doeblin's condition (Section 7).

### E3. Section III A, pp. 9–10: signs

Equation (7) has `2PA + ∑ X_i^int · r_i = 2 E_kin`, where `X_i` is the force "acting on particle i". With this
meaning the mean of `∑ X_i · r_i` is `-2 E_kin`, and the walls contribute `-2PA`
([`RigidMotion.equation7`](../../Metropolis1953/EquationOfState/Virial.lean#L162)). The sum before (9) is printed `-(1/2) ∑ r_ij F_ij`, and (9) is
`-(N m v̄² / 2) π d₀² n̄`; for the repulsive forces of the collisions the internal virial is positive
([`equation9`](../../Metropolis1953/EquationOfState/Collisions.lean#L277), [`RigidMotion.internalVirial_eq`](../../Metropolis1953/EquationOfState/Virial.lean#L209)). All three are right for the opposite of the forces, so (10) is right
([`RigidMotion.equation10`](../../Metropolis1953/EquationOfState/Virial.lean#L230)).

### E4. Section III B, p. 11: the constant in equation (11)

The printed constant is `0.98974329`. The value of `4√3 / 7` is `0.98974332` to eight digits
([`equation11_constant`](../../Metropolis1953/Calculation/Parameters.lean#L209)).

### E5. Section III B, p. 11, and Fig. 5, pp. 17 and 22: the count of the pairs

The text says that the `N_m`, the numbers of pairs in the zones, were averaged over the configurations.
The caption of Fig. 5 gives `PA / NkT - 1 = 64 N_{1/2} / (N² (K² - 1))`. For the mean number of pairs in
one configuration the factor is `N` in the place of `N²` ([`contact_formula`](../../Metropolis1953/Calculation/Zones.lean#L307)). The printed formula and its value
`6.43` for `N_{1/2} = 6301` ([`figure5`](../../Metropolis1953/Calculation/Zones.lean#L318)) are right if the `N_m` were added over the 224 configurations of a
cycle. The mean would be about 28 pairs in the first zones, and `6301` pairs cannot be a mean for one
zone at that density. The factor between `N_{1/2}` and `n̄`, which the text says to depend on `N` and
`K`, depends on `d₀` too; in the formula of the caption it cancels.

### E6. Section V, pp. 14–15: the factor of `C₄`

The factor of `C₄` is printed `8π³ / 135`, in (13) and again in the value `C₄ = 8π³ (0.585) / 135`. It is
`8π⁴ / 135`, as the derivation shows ([`equation13`](../../Metropolis1953/VirialExpansion/Equation13.lean#L19)). The printed number `3.38` belongs to `π⁴`; with `π³`
the value would be less than `1.08` ([`equation14_C₄`](../../Metropolis1953/VirialExpansion/ClosedForms.lean#L196)).

### E7. Section V, p. 15: the measured ratio

"We obtained `A_{4,6} / A_{4,4} = 0.752 (± 0.002)`." The number is the ratio to `A_{4,5}`, the diagram
with one bond less, as the closed forms of the integrals show: `A_{4,6} / A_{4,5}` is within `0.002` of
`0.752`, and `A_{4,6} / A_{4,4}` is less than `0.6` ([`measured_ratio`](../../Metropolis1953/VirialExpansion/CompleteDiagram.lean#L308)). With `A_{4,6} = 0.752 A_{4,5}`
equation (13) gives `C₃ = 3.178`, the printed `3.179` up to the rounding of the ratio; with `0.752 A_{4,4}` it would give less than `2.76`
([`equation14_C₃`](../../Metropolis1953/VirialExpansion/ClosedForms.lean#L155)). The exact integral gives `C₃ = 3.1759`, within `0.004` of the printed value
([`equation14_C₃_exact`](../../Metropolis1953/VirialExpansion/CompleteDiagram.lean#L350)). The closed forms are also in Tables 2 and 3 of
[Clisby and McCoy](https://arxiv.org/abs/cond-mat/0303098).

### E8. Section V, p. 15: the value of `C₄`

The paper gives the sum over the diagrams as `0.585`, with an error of about 5 per cent, and `C₄ = 3.38`. Later
calculations have `B₅ / B₂⁴ = 0.33355604(1)`, after Kratky 1982, in
[Clisby and McCoy](https://arxiv.org/abs/cond-mat/0410511), hence `C₄ = 3.610` and `0.625` for the sum. The
[formula of S. Na](https://doi.org/10.5281/zenodo.23097001) (preprint) for the fifth coefficient, with one
integral over a lens, has `0.33355609`, which gives the same `C₄ = 3.610`. The printed one is too small
by 6.4 per cent. This is not proved here. For `A / A₀ > 2.5`, where the paper uses the expansion, the
difference in the last term is less than one per cent of the sum.

The paper adds that for `A / A₀ > 2.5` "the contribution of succeeding terms in the expansion" is smaller than
its statistical error, about 3 per cent. This is open. The virial coefficients up to the tenth are known from
[later calculations](https://arxiv.org/abs/cond-mat/0410511). With them the terms after `C₄`, up to the one with
the tenth coefficient, add up to 4.7 per cent of the sum of the four terms of (14) at `A / A₀ = 2.5`, and to
3.0 per cent at `2.8`. These percentages are estimates from a finite sum: they leave out all the later
terms, for which no bound is known here. So they do not give a value of `A / A₀` from which the sentence
holds.

### E9. Table I, p. 16

At `ν = 6.5` the value of `A / A₀` is `2.41775`, printed `2.41751` ([`table_areaRatio`](../../Metropolis1953/Calculation/Table.lean#L160)). The other entries of
the row are the same for both values, to the digits printed. In the column `X₂` the formula gives `47.341` and `4.5246` at `ν = 2` and
`ν = 5.5`, printed `47.35` and `4.53` ([`table_freeVolume`](../../Metropolis1953/Calculation/Table.lean#L176)). Two entries of the column `PA₀ / NkT` differ
from `(1 + X₁) A₀ / A` by slightly more than half a unit of the last digit, as they can when `X₁` is
rounded ([`table_pressure`](../../Metropolis1953/Calculation/Table.lean#L219)).

### E10. Misprints

- p. 4: in the line after (2) the volume element of the phase space is printed `d^{2n}p d^{2n}q`, for
  `d^{2N}p d^{2N}q` as in (2).
- p. 8: equations (5) and (6) have the subscripts `i` and `j` (`P_ij`, `ν_i`, `ν_j`, `E_i`, `E_j`), where
  the text around them has the states `r` and `s`. The journal prints `r` and `s`.
- p. 14: the integral that defines `A_{3,3}` is over the positions of all three particles; one of them has
  to be fixed for the normalization by `(π d²)²`.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| p. 8, the approach to the canonical distribution | a system can stay in its state: `P_rr > 0` | two states that are always exchanged (E2) | [`canonical_limit`](../../Metropolis1953/Method/FiniteStates.lean#L364); moves on a finite lattice of positions have the property ([`latticeMove_ergodic`](../../Metropolis1953/Method/FiniteStates.lean#L618)) |
| p. 7, the ergodicity | for rigid spheres, spheres small enough for the square, their number and the maximum displacement | three spheres of diameter `0.51` (E1) | [`rigid_convergence`](../../Metropolis1953/Method/RigidConvergence.lean#L207), [`rigid_equation4`](../../Metropolis1953/Method/RigidConvergence.lean#L238) |
| (2), (4) | the integrals exist: the potential is bounded below at bounded distances, and `F exp(-E / kT)` is integrable | `V(r) = -1 / r³` for two particles in the plane: the integral of `exp(-E / kT)` is infinite | [`naive_method`](../../Metropolis1953/Method/NaiveMonteCarlo.lean#L74), [`convergence`](../../Metropolis1953/Method/Convergence.lean#L204), [`equation4`](../../Metropolis1953/Method/Convergence.lean#L231) |
| (10) | the configurations without overlap have a positive volume | the logarithm of the configuration integral is not defined | [`equation10`](../../Metropolis1953/EquationOfState/Canonical.lean#L104) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Section II in general | two dimensions, as the footnote of p. 3 says | the statements have any dimension |
| The virial theorem for the spheres, (7) and (10) | the spheres do not overlap; only that they exchange impulses when they touch is used | [`RigidMotion`](../../Metropolis1953/EquationOfState/Virial.lean#L28) |
| (8), the mean over the directions | any property of the distribution of the velocities | [`equation8_mean`](../../Metropolis1953/EquationOfState/Collisions.lean#L212) |
| (8) for a moving pair | the canonical distribution: the two velocities are independent and have the mean zero | [`equation8_moving`](../../Metropolis1953/EquationOfState/Collisions.lean#L232) |

## 6. How the formalization reads the paper

- **Configurations.** The square with periodic boundaries is a product of circles of length `L`
  ([`Configuration`](../../palomar/Metropolis1953/Challenge.lean#L100)), in any dimension. The distance between two particles is the shortest one between
  their images ([`minDist`](../../palomar/Metropolis1953/Challenge.lean#L105)), which exists ([`isLeast_minDist`](../../Metropolis1953/Method/Energy.lean#L39)). For a potential that vanishes from the
  distance `L / 2` on, the sum over all the images has only this term ([`tsum_image_eq`](../../Metropolis1953/Method/Energy.lean#L76)).
- **The potential.** `V` is a measurable real function of the distance, bounded below at bounded
  distances. It may tend to infinity at zero or elsewhere. Rigid spheres, whose potential is infinite,
  have their own definitions ([`NoOverlap`](../../palomar/Metropolis1953/Challenge.lean#L148), [`rigidRun`](../../palomar/Metropolis1953/Challenge.lean#L153)).
- **The method.** The particles are moved in the order `1, …, N, 1, …`, each by `α ξ₁` and `α ξ₂` with
  independent `ξ` uniform on `(-1, 1)`, and `ξ₃` uniform on `(0, 1)` decides about a move that raises the
  energy ([`move`](../../palomar/Metropolis1953/Challenge.lean#L134), `run`). The random numbers are an infinite sequence with the product measure
  ([`randomNumbers`](../../palomar/Metropolis1953/Challenge.lean#L122)).
- **Equation (4).** The equality is the limit for a large number `M` of moves. For each fixed `F` that has
  a canonical average and each initial configuration, it holds with probability one. The event of
  probability one may depend on both, and none serves for all `F`: the set of the configurations that one
  sequence of moves visits is countable, so its indicator has the canonical average zero, but the mean one along these moves ([`equation4`](../../Metropolis1953/Method/Convergence.lean#L231)).
- **"Does choose configurations with a probability exp (-E/kT)" (p. 7).** After `n` moves the probability of every set
  differs from the canonical one by at most `C rⁿ` with `r < 1` ([`convergence`](../../Metropolis1953/Method/Convergence.lean#L204)).
- **The ensemble.** For the argument of pp. 7 and 8 the states are finitely many, and an ensemble is a
  function on them, the number of systems in each state ([`ensemble`](../../palomar/Metropolis1953/Challenge.lean#L87)). The moves of the `N` particles have
  their own symmetric matrices, applied in turn. Positions that are multiples of a smallest step, as in a
  machine, give an example with every energy ([`lattice_canonical_limit`](../../Metropolis1953/Method/FiniteStates.lean#L629)).
- **The naive method is not practical.** "With high probability" is a bound for rigid spheres: a random
  configuration of the paper's 224 spheres has no overlap with a probability below `10⁻¹¹` for `ν ≤ 7`
  ([`noOverlap_lt`](../../Metropolis1953/Method/NaiveMonteCarlo.lean#L309)).
- **Advice on `α`.** A small `α` gives a slow approach, because `n` moves change a coordinate
  of a particle by at most `α (n / N + 1)` ([`small_steps`](../../Metropolis1953/Method/Moves.lean#L524)). For a large `α` most moves of rigid spheres are
  forbidden: for `2α ≤ L` the chance of an allowed move is at most the area of the positions in which the
  sphere overlaps no other, divided by `(2α)²` ([`large_steps`](../../Metropolis1953/Method/Moves.lean#L559)).
- **Counting again.** The paper removes the systems whose move from `s` to `r` was forbidden, and says that
  this reduces the number in `s` relative to `r` ([`recount_pair`](../../Metropolis1953/Method/FiniteStates.lean#L495)). If the configurations after all
  forbidden moves are left out, the comparison holds for a state `r` of the highest energy ([`recount_lt`](../../Metropolis1953/Method/FiniteStates.lean#L508)),
  and not for every pair.
- **Rigid spheres.** That `ΔE` is zero or infinity is read as a limit of finite heights of the potential.
  For a configuration without overlap at first, a fixed sequence of random numbers, with `ξ₃ > 0` in every
  move, and a fixed number of moves, there is a height from which on the method agrees with the rule that an
  overlap is forbidden. This height may depend on the random numbers and on the number of moves: with a
  fixed finite height, a move from a configuration without overlap to one with an overlap is allowed with
  the positive probability `exp(-ΔE / kT)` ([`run_eq_rigidRun`](../../Metropolis1953/Method/RigidSpheres.lean#L84)).
- **The motion of the spheres.** For the virial theorem the square has walls, and the motion is a sequence
  of free flights between events in which spheres that touch exchange impulses along the line of centres
  ([`RigidMotion`](../../Metropolis1953/EquationOfState/Virial.lean#L28)). The pressure is the mean impulse on the walls per time and length.
- **The mean force (8).** As in the paper, a particle of radius `d₀` stands among point particles, whose
  density at its surface is `n̄`. The particles that collide in a short time are in an area that is
  calculated ([`collision_area`](../../Metropolis1953/EquationOfState/Collisions.lean#L73)), and each gives the impulse `2 m v cos φ` ([`elastic_recoil`](../../Metropolis1953/EquationOfState/Collisions.lean#L24)). When the
  central particle moves too, the mean force is the same ([`equation8_moving`](../../Metropolis1953/EquationOfState/Collisions.lean#L232)).
- **Equation (8) for one motion.** That a single motion of the spheres has the mean force (8) over a long
  time is an assumption of statistical mechanics, which the paper makes with its averages. It is a
  hypothesis of [`RigidMotion.equation10`](../../Metropolis1953/EquationOfState/Virial.lean#L230). In the canonical ensemble nothing of the kind is needed
  ([`equation10`](../../Metropolis1953/EquationOfState/Canonical.lean#L104)).
- **Equation (10) twice.** The paper derives it for the motion of the spheres ([`RigidMotion.equation10`](../../Metropolis1953/EquationOfState/Virial.lean#L230)),
  and uses it with averages over the canonical ensemble. [`equation10`](../../Metropolis1953/EquationOfState/Canonical.lean#L104) is the statement for this
  ensemble, with the pressure `kT d(log Z) / dA` and the density `n̄` at the surface as the limit of
  [`densityNearContact`](../../palomar/Metropolis1953/Challenge.lean#L180), which is proved to exist.
- **The density at the surface.** [`densityNearContact`](../../palomar/Metropolis1953/Challenge.lean#L180) counts the pairs at a distance between `d₀` and
  `d₀ + ε`, by the distance in the periodic square, and divides their mean number per particle by the area
  `π (d₀ + ε)² - π d₀²` of the full ring in the Euclidean plane. When `d₀ < L / 2`, as in the paper's
  calculations, a thin ring lies in the square of side `L` around the particle, and the positions at these
  distances in the periodic square have the same area. When `d₀ = L / 2` the ratio of the two areas tends to
  one, and the limit is the same. When `d₀ > L / 2` the area in the periodic square is smaller, also in the
  limit. For two discs of diameter `0.6` in the unit square only about a quarter of the circle lies in the
  square around a disc, so the density for the area of this part is about four times as large, and (10) does not hold with
  it. For `N = 0` there is no surface: the density is zero by the convention `x / 0 = 0`, and the pressure is
  zero because the configuration integral is one.
- **Equation (13).** It is an expansion for large systems: the limit of `log(Z / N!) / N` at a constant
  area per particle exists for large areas, and its derivative has the expansion with an error of the order
  `(A₀ / A)⁵` ([`equation13`](../../Metropolis1953/VirialExpansion/Equation13.lean#L19)). "Large" is a constant that the theorem does not give. The whole series
  converges there too ([`RepulsiveInteraction.exists_virial_expansion`](https://github.com/vltanh/lean4-cluster-expansion/blob/5d5287bca0f8658bd7607a55daab86ceb431d4cc/ClusterExpansion/Torus/Limit.lean#L73) in the package).
- **Cluster integrals.** One particle is at the origin, and the volume is divided by `(π d²)^{i-1}`
  ([`bondedVolume`](../../palomar/Metropolis1953/Challenge.lean#L190)), which makes it independent of `d` ([`bondedVolume_diameter`](../../Metropolis1953/VirialExpansion/ClusterIntegrals.lean#L104)).
- **Numbers.** A printed value is compared with the formula by a bound on the difference, half a unit of
  the last digit unless the docstring says otherwise.

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formal proof | Reason | E-item |
| --- | --- | --- | --- | --- |
| The approach to the canonical distribution, pp. 7–8: [`canonical_limit`](../../Metropolis1953/Method/FiniteStates.lean#L364) | "These two facts mean": the ergodicity and the direction of the net flow (6) give the limit | the sum of `(ν_s - c w_s)² / w_s` over the states, with `w_s = exp(-E_s / kT)`, is not increased by a move, since the canonical ensemble is balanced between any two states; a cycle of the moves of all particles decreases it by a fixed factor | the paper's step is a gap: the two facts do not give the limit | E2 |
| Equation (7) for rigid spheres: [`RigidMotion.equation7`](../../Metropolis1953/EquationOfState/Virial.lean#L162) | the virial theorem of Clausius, by name | the argument of Clausius for a motion with impulses: `∑ m v_i · r_i` is bounded, so the mean of its changes tends to zero | the theorem is about forces that are functions of the time, and the forces between rigid spheres are impulses | |
| Equation (10) in the canonical ensemble, p. 10: [`equation10`](../../Metropolis1953/EquationOfState/Canonical.lean#L104) | the virial theorem and the mean force of the collisions | the scaling `Z(A) = A^N z(d₀ / √A)` and the derivative of `z`, which the density at the surface gives | the pressure of the ensemble is `kT d(log Z) / dA`, in which no motion enters; the paper's argument is that of [`RigidMotion.equation10`](../../Metropolis1953/EquationOfState/Virial.lean#L230) | |
| The method on the configurations of the periodic square, pp. 6–9: [`convergence`](../../Metropolis1953/Method/Convergence.lean#L204), [`equation4`](../../Metropolis1953/Method/Convergence.lean#L231), and for small rigid spheres [`rigid_convergence`](../../Metropolis1953/Method/RigidConvergence.lean#L207), [`rigid_equation4`](../../Metropolis1953/Method/RigidConvergence.lean#L238) | the argument of pp. 7–8 for finitely many states | after some sweeps the law of the configuration is at least a fixed positive measure, whatever the initial configuration (Doeblin's condition), since a chain of short moves that carry each particle to a random point is allowed with a positive probability; this gives a geometric rate, a bound for the mean square of the sums of a bounded property, hence the law of large numbers for it, and with the maximal ergodic theorem the same for every property that has a canonical average | the number of systems in a state has no meaning when the states are a continuum, and equation (4) is about averages along one sequence of moves, which the paper's argument does not reach | E1, E2 |

## 8. What each result depends on

Every claim with the label that its docstring carries, its theorems, and the cited results that their proofs
use, from the output of [`scripts/Audit.lean`](../../scripts/Audit.lean). All depend only on the three standard axioms. The route check
([`scripts/route_check.py`](../../scripts/route_check.py)) compares the results that each proof uses with those that the paper's argument
uses ([`docs/Metropolis1953/paper_routes.tsv`](paper_routes.tsv)); the differences are recorded with their reasons in
[`docs/Metropolis1953/route_differences.tsv`](route_differences.tsv).

**Section II, pp. 3–9**

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| `II:minimum-distance` | [`isLeast_minDist`](../../Metropolis1953/Method/Energy.lean#L39) |  |
| `II:one-image` | [`image_unique`](../../Metropolis1953/Method/Energy.lean#L59), [`tsum_image_eq`](../../Metropolis1953/Method/Energy.lean#L76) |  |
| `eq:2` | [`canonicalAverage_eq_phaseSpace`](../../Metropolis1953/Method/Energy.lean#L153) |  |
| `II:naive` | [`naive_method`](../../Metropolis1953/Method/NaiveMonteCarlo.lean#L74) |  |
| `II:naive-impractical` | [`noOverlap_le`](../../Metropolis1953/Method/NaiveMonteCarlo.lean#L254), [`noOverlap_lt`](../../Metropolis1953/Method/NaiveMonteCarlo.lean#L309) |  |
| `eq:3` | [`equation3`](../../Metropolis1953/Method/Moves.lean#L63) |  |
| `II:chance` | [`chance`](../../Metropolis1953/Method/Moves.lean#L84) |  |
| `eq:4` | [`equation4`](../../Metropolis1953/Method/Convergence.lean#L231) |  |
| `II:reach` | [`reach`](../../Metropolis1953/Method/Moves.lean#L469) |  |
| `II:reach-lattice` | [`latticeMove_ergodic`](../../Metropolis1953/Method/FiniteStates.lean#L618) |  |
| `II:reach-rigid` | [`rigid_not_ergodic`](../../Metropolis1953/Method/RigidSpheres.lean#L348) |  |
| `II:interchange` | [`energy_comp_perm`](../../Metropolis1953/Method/Energy.lean#L94), [`canonicalAverage_comp_perm`](../../Metropolis1953/Method/Energy.lean#L114) |  |
| `II:symmetric` | [`displaced_support`](../../Metropolis1953/Method/Moves.lean#L111), [`displaced_symmetric`](../../Metropolis1953/Method/Moves.lean#L200) |  |
| `eq:5` | [`equation5`](../../Metropolis1953/Method/FiniteStates.lean#L56) |  |
| `eq:6` | [`equation6`](../../Metropolis1953/Method/FiniteStates.lean#L66) |  |
| `II:balance` | [`canonical_balance`](../../Metropolis1953/Method/FiniteStates.lean#L91) |  |
| `II:canonical` | [`canonical_limit`](../../Metropolis1953/Method/FiniteStates.lean#L364) |  |
| `II:canonical-stay` | [`canonical_limit_needs_stay`](../../Metropolis1953/Method/FiniteStates.lean#L424) |  |
| `II:canonical-lattice` | [`lattice_canonical_limit`](../../Metropolis1953/Method/FiniteStates.lean#L629) |  |
| `II:canonical-stationary` | [`move_stationary`](../../Metropolis1953/Method/Moves.lean#L274) |  |
| `II:canonical-space` | [`convergence`](../../Metropolis1953/Method/Convergence.lean#L204) |  |
| `II:recount` | [`recount`](../../Metropolis1953/Method/FiniteStates.lean#L479), [`recount_pair`](../../Metropolis1953/Method/FiniteStates.lean#L495), [`recount_lt`](../../Metropolis1953/Method/FiniteStates.lean#L508) |  |
| `II:small-steps` | [`small_steps`](../../Metropolis1953/Method/Moves.lean#L524) |  |
| `II:large-steps` | [`large_steps`](../../Metropolis1953/Method/Moves.lean#L559) |  |
| `II:rigid` | [`noOverlap_rigidRun`](../../Metropolis1953/Method/RigidSpheres.lean#L67), [`run_eq_rigidRun`](../../Metropolis1953/Method/RigidSpheres.lean#L84) |  |
| `II:rigid-canonical` | [`rigid_convergence`](../../Metropolis1953/Method/RigidConvergence.lean#L207) |  |
| `II:rigid-mean` | [`rigid_equation4`](../../Metropolis1953/Method/RigidConvergence.lean#L238) |  |

**Section III A, pp. 9–10**

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| `clausius:virial` | [`Clausius1870.virial_theorem`](../../Metropolis1953/External/Clausius1870/VirialTheorem.lean#L23) |  |
| `eq:7` | [`RigidMotion.totalVirial_eq`](../../Metropolis1953/EquationOfState/Virial.lean#L100), [`RigidMotion.equation7`](../../Metropolis1953/EquationOfState/Virial.lean#L162) |  |
| `IIIA:maxwell` | [`phaseAverage_momentum`](../../Metropolis1953/Method/Maxwell.lean#L113), [`rigid_momenta`](../../Metropolis1953/Method/Maxwell.lean#L187) |  |
| `IIIA:isotropic` | [`phaseAverage_rotation`](../../Metropolis1953/Method/Maxwell.lean#L163) |  |
| `eq:8` | [`collision_area`](../../Metropolis1953/EquationOfState/Collisions.lean#L73), [`elastic_recoil`](../../Metropolis1953/EquationOfState/Collisions.lean#L24), [`elastic_collision`](../../Metropolis1953/EquationOfState/Collisions.lean#L44), [`equation8`](../../Metropolis1953/EquationOfState/Collisions.lean#L153), [`equation8_mean`](../../Metropolis1953/EquationOfState/Collisions.lean#L212), [`equation8_moving`](../../Metropolis1953/EquationOfState/Collisions.lean#L232) |  |
| `eq:9` | [`equation9`](../../Metropolis1953/EquationOfState/Collisions.lean#L277), [`RigidMotion.internalVirial_eq`](../../Metropolis1953/EquationOfState/Virial.lean#L209) |  |
| `IIIA:kinetic` | [`phaseAverage_kineticEnergy`](../../Metropolis1953/Method/Maxwell.lean#L238) |  |
| `eq:10` | [`RigidMotion.equation10`](../../Metropolis1953/EquationOfState/Virial.lean#L230) |  |
| `eq:10-canonical` | [`equation10`](../../Metropolis1953/EquationOfState/Canonical.lean#L104) |  |

**Section III B, pp. 10–12, 17**

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| `IIIB:lattice` | [`trigonalLattice_neighbours`](../../Metropolis1953/Calculation/Parameters.lean#L106), [`trigonalLattice_noOverlap`](../../Metropolis1953/Calculation/Parameters.lean#L124) |  |
| `IIIB:scaling` | [`configurationIntegral_scaling`](../../Metropolis1953/EquationOfState/Canonical.lean#L65), [`densityNearContact_scaling`](../../Metropolis1953/EquationOfState/Canonical.lean#L71) |  |
| `eq:11` | [`equation11`](../../Metropolis1953/Calculation/Parameters.lean#L202), [`equation11_constant`](../../Metropolis1953/Calculation/Parameters.lean#L209) |  |
| `IIIB:cell` | [`unitCell`](../../Metropolis1953/Calculation/Parameters.lean#L137), [`unitCell_noOverlap`](../../Metropolis1953/Calculation/Parameters.lean#L168) |  |
| `eq:12` | [`existsUnique_inZone`](../../Metropolis1953/Calculation/Zones.lean#L34), [`volume_inZone`](../../Metropolis1953/Calculation/Zones.lean#L89) |  |
| `IIIB:half` | [`half_index`](../../Metropolis1953/Calculation/Zones.lean#L260) |  |
| `IIIB:contact` | [`tendsto_zonePairs`](../../Metropolis1953/Calculation/Zones.lean#L276), [`contact_formula`](../../Metropolis1953/Calculation/Zones.lean#L307), [`figure5`](../../Metropolis1953/Calculation/Zones.lean#L318) |  |

**Section IV, pp. 12, 13, 16, 17**

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| `IV:average` | [`mean_of_runs`](../../Metropolis1953/Calculation/Zones.lean#L324) |  |
| `IV:table` | [`table_areaRatio`](../../Metropolis1953/Calculation/Table.lean#L160), [`table_freeVolume`](../../Metropolis1953/Calculation/Table.lean#L176), [`table_virial`](../../Metropolis1953/Calculation/Table.lean#L192), [`table_pressure`](../../Metropolis1953/Calculation/Table.lean#L219) |  |

**Section V, pp. 13–15**

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| `mayer:expansion` | [`Mayer1940.virial_expansion`](../../Metropolis1953/External/Mayer1940/RigidDisks.lean#L149) |  |
| `eq:13` | [`equation13`](../../Metropolis1953/VirialExpansion/Equation13.lean#L19) | [`Mayer1940.virial_expansion`](../../Metropolis1953/External/Mayer1940/RigidDisks.lean#L149) |
| `V:cluster-integrals` | [`bondedVolume_diameter`](../../Metropolis1953/VirialExpansion/ClusterIntegrals.lean#L104), [`bondedVolume_congr`](../../Metropolis1953/VirialExpansion/ClusterIntegrals.lean#L129), [`threeParticle_diagram`](../../Metropolis1953/VirialExpansion/Diagrams.lean#L367), [`fourParticle_diagrams`](../../Metropolis1953/VirialExpansion/Diagrams.lean#L379), [`fiveParticle_diagrams`](../../Metropolis1953/VirialExpansion/Diagrams.lean#L391) |  |
| `V:trials` | [`trials`](../../Metropolis1953/VirialExpansion/ClusterIntegrals.lean#L186) |  |
| `V:algebraic` | [`A33_eq`](../../Metropolis1953/VirialExpansion/ClosedForms.lean#L70), [`A44_eq`](../../Metropolis1953/VirialExpansion/ClosedForms.lean#L87), [`A45_eq`](../../Metropolis1953/VirialExpansion/ClosedForms.lean#L110) |  |
| `V:ratio` | [`A46_eq`](../../Metropolis1953/VirialExpansion/CompleteDiagram.lean#L276), [`measured_ratio`](../../Metropolis1953/VirialExpansion/CompleteDiagram.lean#L308) |  |
| `eq:14` | [`equation14`](../../Metropolis1953/VirialExpansion/ClosedForms.lean#L128), [`equation14_C₃`](../../Metropolis1953/VirialExpansion/ClosedForms.lean#L155), [`C₃_eq`](../../Metropolis1953/VirialExpansion/CompleteDiagram.lean#L333), [`equation14_C₃_exact`](../../Metropolis1953/VirialExpansion/CompleteDiagram.lean#L350), [`equation14_C₄`](../../Metropolis1953/VirialExpansion/ClosedForms.lean#L196) |  |
| `V:error` | [`last_coefficient_error`](../../Metropolis1953/Calculation/Table.lean#L238) |  |

## 9. Not formalized

- The results of the calculations: the column `X₁` of Table I and the figures 4 and 5, the agreement of the
  curves with the free volume theory and the virial expansion, the absence of a phase transition, the
  statistical error of about 3 per cent, and the values measured for the cluster integrals of five particles.
  The theorems on the tables take these numbers as they are printed.
- The fraction of forbidden moves, about one half, the number of cycles before equilibrium, and the times
  on the Maniac.
- That the approach to the canonical distribution takes longer for a very small or a very large `α` (p. 8).
  Only the reasons that the paper gives are stated ([`small_steps`](../../Metropolis1953/Method/Moves.lean#L524), [`large_steps`](../../Metropolis1953/Method/Moves.lean#L559)).
- The middle square process for the random numbers. The theorems are for independent uniform numbers.
- That "the contribution of succeeding terms" of (13) is small for `A / A₀ > 2.5` (p. 15). The known
  coefficients, up to the tenth, give only an estimate, which is above the statistical error near `2.5` (E8),
  and no proof of the convergence of the series there is
  known (Section 10).
- The remarks with no precise statement: on systems with two phases and statistical fluctuations (p. 4),
  and on the radial distribution function at large distances and the time per cycle (p. 12).
- In the conclusion of the journal version only: that runs with 56 and with 224 particles agreed within
  the statistical error, and that several hundred particles seem sufficient for one phase. It also calls
  "five-term" the expansion that the report calls "four term".

## 10. The paper in the literature

Search date: 2026-12-22, in Crossref, arXiv, OpenAlex, OSTI, the Internet Archive and GitHub. Works marked
* were read only in their abstract or through the work named with them. The closest works are listed,
with every correction found.

### Before the paper

- Clausius's theorem of 1870 is the source of (7).
- L. Tonks*, Phys. Rev. 50 (1936), 955, <https://doi.org/10.1103/PhysRev.50.955>, has the first two terms
  of the expansion for discs, with `C₁ = 1.814` and `C₂ = 2.573`, in its abstract.
- J. E. Mayer and M. G. Mayer, [*Statistical Mechanics*](https://archive.org/details/statisticalmecha029112mbp)
  (1940), Chapter 13, derive the expansion (13) for any pair potential, by the argument described in
  Section 2.
- W. W. Wood, J. Chem. Phys. 20 (1952), 1334, <https://doi.org/10.1063/1.1700747>, gives the free volume
  equation of rigid spheres in space with which the paper compares its results.
- The paper says that J. E. Mayer and S. Ulam proposed the method independently, Mayer for the liquid state,
  and that B. Alder, J. Kirkwood, S. Frankel and V. Lewinson discussed a very similar application.
- J. Gubernatis, *Marshall Rosenbluth and the Metropolis algorithm*, Phys. Plasmas 12 (2005), 057303,
  <https://doi.org/10.1063/1.1887186>, tells the history of the work from a talk of M. N. Rosenbluth.

### Concurrent work

- M. Rosenbluth*, *Proof of Validity of Monte Carlo Method for Canonical Averaging*, report AECU-2773
  (1953), <https://www.osti.gov/biblio/4375263>, reprinted in AIP Conf. Proc. 690 (2003), 32,
  <https://doi.org/10.1063/1.1632114>, is meant as a more rigorous proof by one of the authors. The text was
  not open to this search, so it is not known here how it treats E2.
- B. Alder, S. Frankel and V. Lewinson, J. Chem. Phys. 23 (1955), 417, calculate the distribution function
  of rigid spheres, at high densities by a method that they call identical to the one of this paper.

### Since the paper

The equation of state:

- M. N. Rosenbluth and A. W. Rosenbluth, J. Chem. Phys. 22 (1954), 881, apply the method to rigid spheres in space
  and to Lennard-Jones molecules in the plane.
- W. W. Wood and J. D. Jacobson, J. Chem. Phys. 27 (1957), 1207, <https://doi.org/10.1063/1.1743956>, find
  two branches of the equation of state of spheres in space, and say that such a phenomenon may have been
  missed in the first calculations.
- W. W. Wood, report LA-2827 (1962), <https://www.osti.gov/biblio/4672917>, repeats the calculation for 12
  and 48 discs. He finds the pressures of 1953 too low for `A / A₀` between about `1.3` and `1.5`, quite likely
  because the runs were too short to forget the initial lattice, and the expansion up to `C₄` satisfactory
  within his errors only near `A / A₀ = 3.9`. For 12 discs in a periodic rectangle at `A / A₀ = 1.15` he finds
  a region that is at least effectively disconnected from that of the hexagonal lattice.
- B. J. Alder and T. E. Wainwright*, Phys. Rev. 127 (1962), 359, <https://doi.org/10.1103/PhysRev.127.359>,
  find for 870 discs a loop in the isotherm, a sign of a transition.
- E. P. Bernard and W. Krauth, Phys. Rev. Lett. 107 (2011), 155704, <https://arxiv.org/abs/1102.4094>, find in
  simulations of discs a first order transition from the liquid to a hexatic phase and a continuous one to
  the solid, where the paper saw no transition.
- B. Li et al., J. Chem. Phys. 157 (2022), 234111, <https://doi.org/10.1063/5.0126437>, repeat the
  calculation for 224 discs. The pressures are somewhat higher than those of 1953, whose runs were much
  shorter than the mixing time.

The convergence of the method:

- W. K. Hastings, Biometrika 57 (1970), 97, <https://doi.org/10.1093/biomet/57.1.97>, gives the general rule
  for moves that are not symmetric.
- V. I. Manousiouthakis and M. W. Deem, J. Chem. Phys. 110 (1999), 2753,
  <https://arxiv.org/abs/cond-mat/9809240>, prove for finitely many states that moves in a fixed order
  converge when some power of the transition matrix is positive, and give examples in which such moves
  oscillate, as in E2.
- P. Diaconis, G. Lebeau and L. Michel, Invent. Math. 185 (2011), 239,
  <https://doi.org/10.1007/s00222-010-0303-6>, prove a geometric rate for `N` discs of radius `ε` in a
  domain with walls, moved in random order, when `N ε` and the steps are small.
- R. Kannan, M. W. Mahoney and R. Montenegro, ISAAC 2003, LNCS 2906, 663,
  <https://doi.org/10.1007/978-3-540-24587-2_68>, prove for discs on a torus that moves of a random particle to
  a uniform position mix in `O(n log n)` steps for a density of at most `1/8`.
- Y. Baryshnikov, P. Bubenik and M. Kahle, Int. Math. Res. Not. 2014, 2577,
  <https://doi.org/10.1093/imrn/rnt012>, prove that `N` discs in a box with walls and shortest side `L` have a
  connected configuration space when `N d₀ < L`. They do not treat the periodic square. In the paper's runs
  `N d₀ / L` is between about 8 and 16.
- G. Carlsson, J. Gorham, M. Kahle and J. Mason, Phys. Rev. E 85 (2012), 011303,
  <https://arxiv.org/abs/1108.5719>, find by calculation how the components for five discs in a square with
  walls appear and merge as the radius varies.
- M. Kahle, Ann. Comb. 16 (2012), 773, <https://arxiv.org/abs/0908.1830>, constructs configurations of
  discs of radius of the order `1 / n` in a square, for arbitrarily large `n`, in which no single disc can
  move, so that the method with a small `α` never leaves them. These configurations have probability zero; for five discs he
  has an example in which, after a slight decrease of the radius, the configurations still fall into parts of
  positive probability.
- P. Höllmer, N. Noirault, B. Li, A. C. Maggs and W. Krauth, J. Stat. Phys. 187 (2022), 31,
  <https://doi.org/10.1007/s10955-022-02908-4>, discuss such packings in a periodic box, at vanishing
  density, and what they mean for the local Metropolis algorithm.
- A. Monemvassitis, A. Guillin and M. Michel, J. Stat. Phys. 190 (2023),
  <https://doi.org/10.1007/s10955-023-03069-8>, study event-chain algorithms, in which a collision passes the
  motion on to the sphere that is hit, and state their ergodicity for hard spheres under a condition on the
  density.
- Y. Yang, M. Xiao and D. Wan, *Configurational-space separation and structure selection in three hard
  squares*, <https://arxiv.org/abs/2609.09936>, find by simulation that the configurations of three hard
  squares in a periodic box separate into two regions above the packing fraction `3/5`, and that the averages of
  a Markov chain differ from those of independent samples over a range of densities.
- O. B. Eriçok and J. K. Mason, *Quotient maps and configuration spaces of hard disks*, Granular Matter 24
  (2022), 76, <https://arxiv.org/abs/2101.00780>, show that the configurations of two labelled discs on a
  hexagonal torus have two components for radii near the maximum, and one component without the labels. The
  example of E1 with three discs in the periodic square was not found in print.

The virial expansion:

- J. Groeneveld*, Phys. Lett. 3 (1962), 50, O. Penrose*, J. Math. Phys. 4 (1963), 1312, and D. Ruelle*, Ann.
  Phys. 25 (1963), 109, prove that the expansion in the activity converges. J. L. Lebowitz and O. Penrose*,
  J. Math. Phys. 5 (1964), 841, prove it for the virial expansion.
- The virial series of discs is proved to converge for `A / A₀ > 25.1` with the constant of Lebowitz and
  Penrose, for `A / A₀ > 15.3` with the constant `0.237961` of Groeneveld's thesis, given by S. Ramawadh and
  S. J. Tate, <https://arxiv.org/abs/1501.00509>, and for `A / A₀ > 12.1` by T. X. Nguyen and R. Fernández,
  J. Stat. Phys. 179 (2020), 448, <https://doi.org/10.1007/s10955-020-02536-w>. The pressure is an analytic
  function of the density for `A / A₀ > 4.97` by M. Michelen and W. Perkins,
  <https://doi.org/10.1007/s00220-022-04559-8>, and for `A / A₀ > 4.11` by the preprint of A. Göbel et al.,
  <https://arxiv.org/abs/2606.28009>, whose bound is on the activity and is converted here with
  `ρ ≥ z / (1 + C z)`. The paper uses the expansion for `A / A₀ > 2.5`.
- J. S. Rowlinson* (Mol. Phys. 7 (1964), 593) and P. C. Hemmer* (J. Chem. Phys. 42 (1965), 1116) have the fourth
  virial coefficient in closed form, according to
  [Clisby and McCoy](https://arxiv.org/abs/cond-mat/0303098), J. Stat. Phys. 114 (2004), 1343. It gives
  `C₃ = 3.1759`, where the paper has `3.179`.
- F. H. Ree and W. G. Hoover*, J. Chem. Phys. 40 (1964), 939, <https://doi.org/10.1063/1.1725286>, calculate
  `B₅ / B₂⁴ = 0.3338 ± 0.0005`, hence `C₄ = 3.613`, the earliest correction of `C₄` found.
- S. Na, *The fifth virial coefficient of hard disks* (2026, preprint), <https://doi.org/10.5281/zenodo.23097001>, has a
  formula for the fifth coefficient in which one integral is left, the integral over a lens of the square
  of an area. Its value agrees with that of E8 to six decimals.

No erratum of the paper was found; the indexes of the journal and its issues to 1955 were searched.

### Formalizations

No earlier formalization of the paper was found, nor one that derives the virial expansion of the pressure
from the configuration integral, or the pressure of rigid spheres from the density at contact. Related
work, none of it used here:

- [lean4-hastings1970](https://github.com/vltanh/lean4-hastings1970) (Lean 4) formalizes the paper of
  Hastings.
- [formal-papers-2026, arXiv:2608.03353](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2608.03353)
  (Lean 4) has the convergence in total variation of the method of Metropolis and Hastings on general spaces
  when the density of the proposed moves is positive, and laws of large numbers. It does not cover moves in
  a small square or in a fixed order.
- [lean-metro](https://github.com/brianyu43/lean-metro) (Lean 4) has the method of Metropolis and Hastings on
  finite sets and Peskun's ordering.
- [MCMC](https://github.com/or4nge19/MCMC) (Lean 4) has the method of Metropolis and Hastings on finite
  sets, and the theorems of Doeblin and Harris for kernels.
- [TauCeti](https://github.com/TauCetiProject/TauCeti) (Lean 4) has the kernel of Metropolis and Hastings on
  general spaces and its reversibility, and the exponential formula for labelled graphs.
- [formal-papers](https://github.com/google-deepmind/formal-papers) (Lean 4) has general Metropolis kernels
  and the convergence of finite chains.
- [physlib](https://github.com/leanprover-community/physlib) (Lean 4) has the identity behind the virial
  theorem at one instant.
- [cluster-expansion-lean](https://github.com/24high/cluster-expansion-lean) (Lean 4) has cluster
  expansions of discrete polymers, and
  [hs-virial-nbc-identity](https://github.com/ukiyois/hs-virial-nbc-identity) (Lean 4) an identity for the
  cluster coefficients of rigid spheres.
- [hard-disk-b5-lean](https://github.com/TEAM-42KR/hard-disk-b5-lean) (Lean 4) defines the virial
  coefficients of rigid discs by the sums over irreducible diagrams, and proves Na's formula for the fifth.
- [Markov_Models](https://www.isa-afp.org/entries/Markov_Models.html) (Isabelle) has the theory of
  discrete Markov chains.

## 11. What's next

### Open directions

- **The method for rigid spheres at a given density.** [`rigid_convergence`](../../Metropolis1953/Method/RigidConvergence.lean#L207) has a bound on the diameter that it
  does not give. The aim is an explicit condition on `N d₀ / L` and `α` that gives the convergence of the
  moves in a fixed order on the periodic square. A proof has to connect any two configurations by single
  moves with room to spare. For a small `α` no condition on the density alone can suffice for every
  initial configuration, by the packings in a periodic square of Höllmer et al. For `α = L / 2`, where a
  particle may move to any point of the square, a bound on the density is enough when the particle is chosen
  at random (Kannan, Mahoney and Montenegro).
- **Three spheres.** For which `d₀` and `α` is the method ergodic for three spheres in the periodic
  square? The argument of [`rigid_not_ergodic`](../../Metropolis1953/Method/RigidSpheres.lean#L348) covers every `d₀ > 1/2` for which three spheres have a
  configuration with all distances greater than `d₀`, and `α² < 4 d₀² - 1`.
- **Equation (13) for the pressure of `N` spheres.** [`equation13`](../../Metropolis1953/VirialExpansion/Equation13.lean#L19) takes the limit of the free energy, and
  then the derivative. That the pressure of a finite system converges to the same function needs bounds on
  the derivatives. E. Pulvirenti and D. Tsagkarogiannis, Commun. Math. Phys. 316 (2012), 289,
  <https://doi.org/10.1007/s00220-012-1576-y>, bound the expansion in the canonical ensemble on a periodic
  box, uniformly in the volume.
- **The rate of convergence.** The rate `r` in [`convergence`](../../Metropolis1953/Method/Convergence.lean#L204) depends on the number of particles in a way
  that says nothing about practical runs. Bounds of the mixing time for local moves of discs are known only
  in the cases of Section 10.

### Simpler proofs

- **The bound of the cluster integrals.** For fixed positions the sum over the connected graphs has the
  sign `(-1)^{n-1}` and is at most the sum over the trees. Both follow together by an induction that
  removes one vertex, without the choice of a tree for each graph in Penrose's proof. The bound is proved
  in this way by S. Poghosyan and D. Ueltschi, J. Math. Phys. 50 (2009), 053509,
  <https://doi.org/10.1063/1.3124770> (Proposition 6.1), and the signs, known since Groeneveld, follow from
  the same recursion. The package uses another induction, on the integrals.
- **Equation (10).** [`equation10`](../../Metropolis1953/EquationOfState/Canonical.lean#L104) obtains the equation of state from the scaling of the configuration
  integral, `Z(A) = A^N z(d₀ / √A)`, and the derivative of `z`, without the motion of the spheres, the
  virial theorem or the mean force of the collisions. It is a theorem beside the paper's argument.

### The formalization

- An explicit area in [`equation13`](../../Metropolis1953/VirialExpansion/Equation13.lean#L19), from the constants of the package.
- A theorem for the value of `C₄` (E8). Na's formula and its proof in Lean would give it with a bound for
  one integral, once that project and this one use the same version of Mathlib.
- A potential that is infinite below a distance and finite beyond it would join the two cases of the
  method, energies with finite values and rigid spheres.
- `Basic/` has a law of large numbers for iterated random maps with Doeblin's condition and the areas
  common to two and to three discs, which depend only on Mathlib and could be contributed there. `External/` has the
  virial theorem for a bounded motion under any forces.
