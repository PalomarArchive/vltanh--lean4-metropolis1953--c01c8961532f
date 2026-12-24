# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper, under standing
  instructions for this kind of work: a claim that is false as printed is formalized in the closest correct
  version, the general theory that Lean lacks goes in packages of its own, and fidelity to the paper comes
  before anything else.
- Formalization: Claude Code 2.1.354, in the VS Code extension, in one session, with Claude Opus 5.6
  (`claude-opus-5-6`) for the main session and all the sub-agents. The package
  [lean4-cluster-expansion](https://github.com/vltanh/lean4-cluster-expansion) was written in the same
  session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.2.
- Review: no person has reviewed the proofs. Sub-agents other than the writers checked the statements
  against the scan of the paper, compared the finished statements and proofs with the paper, and checked
  the findings of the report and its account of the literature, all with Claude Opus 5.6.

## First formalization (2026-12-22)

How it was made:

- The main session read the scan of the paper, which has no TeX source, recomputed its numbers, wrote the
  inventory of its claims, and wrote the statements of the project and of the package.
- Six sub-agents proved the package in parallel: the component and the block of a root, the recursions of
  the integrals, the formal series, their convergence, and the limit of large systems.
- Sub-agents proved the parts of the paper in parallel: the finite states, the energy with the velocities
  and the naive method, the iterated random maps with the moves, the convergence, the rigid spheres, the
  virial theorem with the collisions and the parameters, the canonical ensemble with the zones, the
  diagrams with the virial expansion, and the closed forms.
- A sub-agent compared the statements with the scan while they were being proved. Its corrections
  changed statements: the coefficients of (14) without hypotheses that do not hold, the ergodicity of the
  lattice moves as a claim of its own, equation (4) for every function that has a canonical average.
- Two sub-agents compared the finished statements and proofs with the paper. They found no false statement.
  Their corrections added the count of the moves between two regions with the recount after a forbidden
  move, the velocities of the rigid spheres and the potentials without an upper bound, and corrected
  docstrings, routes and quotations.
- A sub-agent searched the literature, and another checked the report's account of it against the sources.
  It corrected what the report said of Mayer and Mayer's derivation, the ranges of the virial series and
  the work on hard discs, and added works that the search had missed.
- The main session worked out the closed form of the integral `A₄,₆`, which the paper measured, and a
  sub-agent proved it.
- A sub-agent compared the package with its sources. After it, the package proves the convergence of the
  virial series and the existence of the periodic interactions that its limit theorems assume.
- Two sub-agents made the last checks: one of the statements on the closed forms, with its own numerical
  calculation, and one of the findings, the readings and the departures of the report against the pages of
  the paper. They found no false statement. The second corrected page numbers and sentences that claimed
  too much, and added a departure to the report's table.
- The main session integrated the results, wrote the Challenge, the Solution, the audit, the routes and the
  documents, and ran the build, the audit, the route check and Comparator.

Figures, from the start (2026-12-22 09:15 PST) to the completion of [`REPORT.md`](REPORT.md) (2026-12-22 10:49 PST):

| | |
| --- | --- |
| Elapsed time | 1.6 h |
| Sub-agents | 27, at most 11 at once |
| Working time of the sub-agents, summed | 5.0 h |
| Tool calls | 1,304 by sub-agents, 372 by the main session |
| Tokens of the sub-agents | 1.76M output, 6.03M input, 114M cache reads |
| Tokens of the main session | 0.52M output, 1.90M input, 50M cache reads |
| Model calls | Claude Opus 5.6: 1,026 |

The figures come from the transcript of the session (`session_stats.py` of the skill). They include the
package `ClusterExpansion` and the other work of the session, and leave out the last checks and the
publication.

## Revision of the descriptions (2026-12-23)

After the comments of an AI review from outside the session, the main session revised docstrings, the
README, the report and the metadata: the order of the quantifiers in equation (4), the normalization of the
density at the surface in equation (10) and its value without particles, the scope of the property that a
system can stay in its state, the dependence of the height of the potential for rigid spheres on the random
numbers, the estimate of the terms after `C₄`, and the relations to the works of Mayer and Mayer and of
Clausius. A sub-agent checked the revised text against the Lean statements, and corrected conditions that it
left out. The statements and the proofs of the theorems are those of the first formalization. All with Claude
Opus 5.6.
