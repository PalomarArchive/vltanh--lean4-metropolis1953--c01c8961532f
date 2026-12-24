# Metropolis, Rosenbluth, Rosenbluth, Teller and Teller 1953, in Lean

[![Lean Action CI](https://github.com/vltanh/lean4-metropolis1953/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vltanh/lean4-metropolis1953/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of N. Metropolis, A. W. Rosenbluth, M. N. Rosenbluth, A. H. Teller and E. Teller
(1953), "Equation of State Calculations by Fast Computing Machines", J. Chem. Phys. 21, 1087–1092,
<https://doi.org/10.1063/1.1699114>.

The paper introduces the Metropolis algorithm. To calculate the averages of statistical mechanics, it moves the
particles one after another at random, and accepts a move that raises the energy by `ΔE` with the
probability `exp(-ΔE / kT)`; the averages over the moves then replace integrals over all
configurations. The method is applied to rigid spheres in the plane, whose pressure is compared with the
free volume theory and with the first terms of the virial expansion.

Every claim of the paper that has a precise statement is stated and proved, except one on the size of the
terms after `C₄` (E8), and so are the two results that it takes from the literature, the virial theorem
and Mayer's virial expansion. The claims that are false as printed are proved in the closest correct
form. [`RigidMotion.equation10`](Metropolis1953/EquationOfState/Virial.lean#L230) takes the mean force (8) over a long time as a hypothesis, an assumption of
statistical mechanics that the paper makes; no other theorem assumes a step of the paper.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section II, pp. 3 to 8: the method for a general potential, equations (1) to (6) | proved; for finitely many states, the approach to the canonical distribution with the property that a system can stay in its state (E2) |
| Section II, pp. 7 to 9: rigid spheres | the convergence for spheres that are small enough; the ergodicity, claimed for an arbitrary potential, has a counterexample for large rigid spheres and small moves (E1) |
| Section III A, pp. 9 and 10: the equation of state, equations (7) to (10) | proved, with the signs of the forces corrected (E3) |
| Section III B, pp. 10 to 12: the parameters of the calculation, equations (11) and (12) | proved; the constant of (11) and the count of the pairs corrected (E4, E5) |
| Section IV, pp. 12 and 13, and Table I | proved, for the columns that follow from formulas; an entry corrected (E9) |
| Section V, pp. 13 to 15: the virial expansion, equations (13) and (14) | proved, in the limit of large systems, except the claim on the size of the terms after `C₄`, which is open (E8); the factor of `C₄` and the name of a ratio corrected (E6, E7) |

The results of the calculations on the Maniac are not mathematical claims, and are not formalized
([`REPORT.md`](docs/Metropolis1953/REPORT.md), Section 9).

## Main results

The theorems marked ★ are in the Challenge,
[`palomar/Metropolis1953/Challenge.lean`](palomar/Metropolis1953/Challenge.lean), which states them in
Mathlib's vocabulary.

| Paper | Lean | Statement |
| --- | --- | --- |
| The approach to the canonical distribution, pp. 7 and 8 | [`canonical_limit`](Metropolis1953/Method/FiniteStates.lean#L364) ★ | for finitely many states, when every state can be reached and a system can stay in its state: the ensemble tends to the canonical distribution, from any ensemble at first |
| The same for particles in the periodic square | [`convergence`](Metropolis1953/Method/Convergence.lean#L204) ★ | the probability of a set of configurations after `n` moves differs from the canonical one by at most `C rⁿ` with `r < 1` |
| Equation (4), p. 6 | [`equation4`](Metropolis1953/Method/Convergence.lean#L231) ★ | for each fixed `F` that has a canonical average and each initial configuration: with probability one, the mean of `F` over the moves tends to that average |
| Rigid spheres, pp. 7 to 9 | [`rigid_convergence`](Metropolis1953/Method/RigidConvergence.lean#L207) ★, [`rigid_equation4`](Metropolis1953/Method/RigidConvergence.lean#L238) | the same for spheres that are small enough for the square, their number and the maximum displacement |
| The claim "Hence, the method is ergodic", p. 7 | [`rigid_not_ergodic`](Metropolis1953/Method/RigidSpheres.lean#L348) ★ | it fails for three spheres of diameter `0.51` in the unit square and a maximum displacement of at most `0.1` |
| Equation (10), p. 10 | [`RigidMotion.equation10`](Metropolis1953/EquationOfState/Virial.lean#L230), [`equation10`](Metropolis1953/EquationOfState/Canonical.lean#L104) ★ | the pressure of rigid spheres from the density at contact: for the motion of the spheres, by the virial theorem, and for the canonical ensemble. In the canonical ensemble the pairs near contact are counted by their distance in the periodic square, and the density is for the area of the full ring in the Euclidean plane |
| Equation (13), p. 14 | [`equation13`](Metropolis1953/VirialExpansion/Equation13.lean#L19) ★ | the virial expansion to the fifth virial coefficient, with an error of the order `(A₀ / A)⁵` |
| The cluster integrals, p. 14 | [`fiveParticle_diagrams`](Metropolis1953/VirialExpansion/Diagrams.lean#L391), [`A33_eq`](Metropolis1953/VirialExpansion/ClosedForms.lean#L70), [`A44_eq`](Metropolis1953/VirialExpansion/ClosedForms.lean#L87), [`A45_eq`](Metropolis1953/VirialExpansion/ClosedForms.lean#L110), [`A46_eq`](Metropolis1953/VirialExpansion/CompleteDiagram.lean#L276) ★ | the diagrams of Fig. 6 with their multiplicities, and the integrals for three and four particles in closed form ([`closed_forms`](palomar/Metropolis1953/Challenge.lean#L358) in the Challenge) |
| The measured ratio, p. 15 | [`measured_ratio`](Metropolis1953/VirialExpansion/CompleteDiagram.lean#L308) ★ | `A₄,₆ / A₄,₅` is within `0.002` of the measured `0.752`, and `A₄,₆ / A₄,₄` is less than `0.6` |
| Equation (14), p. 15 | [`equation14`](Metropolis1953/VirialExpansion/ClosedForms.lean#L128) ★, [`equation14_C₃_exact`](Metropolis1953/VirialExpansion/CompleteDiagram.lean#L350), [`equation14_C₃`](Metropolis1953/VirialExpansion/ClosedForms.lean#L155), [`equation14_C₄`](Metropolis1953/VirialExpansion/ClosedForms.lean#L196) | `C₁`, `C₂`, `C₃` from the exact integrals; `C₃` and `C₄` also from the values that the paper measured |
| Table I, p. 16 | [`table_areaRatio`](Metropolis1953/Calculation/Table.lean#L160), [`table_freeVolume`](Metropolis1953/Calculation/Table.lean#L176), [`table_virial`](Metropolis1953/Calculation/Table.lean#L192), [`table_pressure`](Metropolis1953/Calculation/Table.lean#L219) | the columns that follow from formulas |

Every claim of the paper with its Lean name is in [`REPORT.md`](docs/Metropolis1953/REPORT.md), Section 8,
and the readings of the statements are in its Section 6.

## What the audit found

| | Finding |
| --- | --- |
| E1 | The method is not ergodic for all rigid spheres: a forbidden move can separate parts of the configurations for ever |
| E2 | Ergodicity and the direction of the net flow between two states do not give the approach to the canonical distribution. A further property is needed. For finitely many states it is enough that a system can stay in its state, as on a finite lattice of positions; the convergence in the continuous square has a separate proof |
| E3 | The signs of the forces in equation (7) and before (9) are reversed; they cancel in (10) |
| E4, E9 | The last digits of the constant in (11), and an entry of Table I |
| E5 | The formula of Fig. 5 is right for the number of pairs added over a cycle of moves, not for the mean of the text |
| E6 | The factor of `C₄` is `8π⁴/135`, printed `8π³/135` |
| E7 | The measured ratio `0.752` is `A₄,₆ / A₄,₅`, printed `A₄,₆ / A₄,₄` |
| E8 | Later calculations give `C₄ = 3.610`; the printed `3.38` has a stated error of about 5 per cent. That the terms after `C₄` are smaller than the statistical error for `A / A₀ > 2.5` is open: an estimate from the coefficients up to the tenth is above it near `2.5` |

None affects the equation of state (10) or the conclusions of the paper. E1 limits the method for rigid
spheres: from some configurations, which exist even at low density when there are many spheres, small
moves do not reach all the others (Section 10 of the report). The details, with the misprints, are in
[`REPORT.md`](docs/Metropolis1953/REPORT.md), Sections 3 to 5. The formal proofs follow the paper's
arguments, except at the steps listed with their reasons in its Section 7.

## Trust

- `lake build` succeeds. The only `sorry`s are the Challenge's, by design, and there is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only on
  [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the
  paper's argument uses; the differences, with their reasons, are in
  [`route_differences.tsv`](docs/Metropolis1953/route_differences.tsv).
- Comparator accepts the Solution against the Challenge.
- The statements, the proofs, the findings and the account of the literature were checked against the
  pages of the paper and the sources by AI reviewers other than their writers. No person has reviewed the
  proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | measure theory, probability, analysis, graphs |
| [lean4-cluster-expansion](https://github.com/vltanh/lean4-cluster-expansion) (`ClusterExpansion`) | Mayer's cluster and virial expansions for repulsive interactions, and the limit of large systems |

## Palomar

The submission is in [`palomar/Metropolis1953/`](palomar/Metropolis1953):
[`Challenge.lean`](palomar/Metropolis1953/Challenge.lean) states the theorems of record in Mathlib's
vocabulary, [`Solution.lean`](palomar/Metropolis1953/Solution.lean) proves them from the library, and
[`comparator.json`](palomar/Metropolis1953/comparator.json) configures Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Metropolis1953/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Metropolis1953/`](Metropolis1953) | the paper's library: `Defs` (the definitions of the Challenge), `Method` (Section II), `EquationOfState` (Section III A), `Calculation` (Sections III B and IV) and `VirialExpansion` (Section V) |
| [`Metropolis1953/Basic/`](Metropolis1953/Basic) | general mathematics: iterated random maps under Doeblin's condition, and the areas common to two and to three discs |
| [`Metropolis1953/External/`](Metropolis1953/External) | the cited results, one directory for each source |
| [`palomar/Metropolis1953/`](palomar/Metropolis1953) | the Palomar submission |
| [`docs/Metropolis1953/`](docs/Metropolis1953) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- The paper in the literature, and other formalizations of its subject:
  [`REPORT.md`](docs/Metropolis1953/REPORT.md), Section 10; what could come next: Section 11.
- [lean4-hastings1970](https://github.com/vltanh/lean4-hastings1970) formalizes the paper that
  generalized the method.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](docs/Metropolis1953/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
