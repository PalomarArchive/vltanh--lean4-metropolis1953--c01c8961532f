# The results the paper cites

One directory per source, `Metropolis1953/External/<Source>/`, with modules
`Metropolis1953.External.<Source>.…` and declarations in the namespace `Metropolis1953.<Source>`. Each
result is proved. These modules import Mathlib, the package `ClusterExpansion` and the definitions of
[`Metropolis1953/Defs.lean`](../Defs.lean), but none of the paper's sections.

| Source | Result | Where the paper uses it | Argument of the proof |
| --- | --- | --- | --- |
| Clausius 1870 | the virial theorem, [`Clausius1870.virial_theorem`](Clausius1870/VirialTheorem.lean#L23) | Section III A, p. 9, equation (7), by name | the derivative of the bounded quantity `∑ m v_i · r_i` has the mean zero |
| Mayer and Mayer 1940, pp. 277–291 | the virial expansion of rigid spheres in the plane, by irreducible diagrams, [`Mayer1940.virial_expansion`](Mayer1940/RigidDisks.lean#L149) | Section V, p. 13, equation (13) | the package `ClusterExpansion`, whose README names the argument of each step |

**What was read.** Pages 277 to 291, Appendix AX and the beginning of Appendix AXI of Mayer and
Mayer. Their derivation is for any pair
potential, with formal expansions, and replaces the logarithm of a sum by the logarithm of its largest
term, a step that they call rigorous only for positive cluster integrals. The statement here is for rigid spheres,
in the limit of large systems, with the first terms of the expansion and a bound of the error. Clausius's
paper was not read; the theorem is stated in its usual form, for forces that are continuous functions of
the time.

The motion of rigid spheres has impulses in the place of continuous forces. Its virial theorem is proved
in the paper's library, by the same argument ([`RigidMotion.equation7`](../EquationOfState/Virial.lean#L162)).

## References

- R. Clausius, *Ueber einen auf die Wärme anwendbaren mechanischen Satz*, Annalen der Physik 217 (1870),
  124–130.
- J. E. Mayer and M. G. Mayer, *Statistical Mechanics*, Wiley, 1940,
  <https://archive.org/details/statisticalmecha029112mbp>.
