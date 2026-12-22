module

public import ClusterExpansion.Graph.Basic
public import Metropolis1953.Defs

/-! # Section V: the diagrams

The irreducible cluster integrals belong to the two-connected graphs: `k` bonds between `i` particles
that keep them together when any one is taken away. Fig. 6 shows the different diagrams. -/

@[expose] public section

namespace Metropolis1953

open Finset

/-- The graph with the given bonds. -/
def bondGraph {n : ℕ} (bonds : List (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | ∃ b ∈ bonds, e = s(b.1, b.2)}

/-- The diagrams with four particles in Fig. 6, with the numbers of the ways to number their particles. -/
def fourParticleDiagrams : List (ℕ × List (Fin 4 × Fin 4)) :=
  [(3, [(0, 1), (1, 2), (2, 3), (3, 0)]), (6, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]),
    (1, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)])]

/-- The diagrams with five particles in Fig. 6, in the order of equation (13), with the numbers of the
ways to number their particles. -/
def fiveParticleDiagrams : List (ℕ × List (Fin 5 × Fin 5)) :=
  [(12, pentagon), (60, (4, 2) :: pentagon), (10, threePaths), (30, (0, 3) :: (4, 2) :: pentagon),
    (60, (0, 3) :: (0, 2) :: pentagon), (10, (0, 2) :: threePaths),
    (30, (0, 3) :: (0, 2) :: (4, 2) :: pentagon), (15, (4, 1) :: (0, 3) :: (0, 2) :: pentagon),
    (10, (4, 1) :: (0, 3) :: (0, 2) :: (4, 2) :: pentagon),
    (1, (4, 1) :: (0, 3) :: (0, 2) :: (4, 2) :: (1, 3) :: pentagon)]

/-- **The diagram of three particles** (`V:cluster-integrals`), p. 14: the triangle is the only
irreducible one. -/
theorem threeParticle_diagram (G : SimpleGraph (Fin 3)) :
    G.IsTwoConnectedOn univ ↔ G = bondGraph [(0, 1), (1, 2), (2, 0)] := by
  sorry

open scoped Classical in
/-- **The diagrams of four particles** (`V:cluster-integrals`), p. 14 and Fig. 6: an irreducible graph on
four particles has exactly one of the three diagrams, and each diagram belongs to the given number of
graphs. -/
theorem fourParticle_diagrams :
    (∀ G : SimpleGraph (Fin 4), G.IsTwoConnectedOn univ ↔
      ∃ l ∈ fourParticleDiagrams, Nonempty (bondGraph l.2 ≃g G)) ∧
    (fourParticleDiagrams.Pairwise fun l l' ↦ IsEmpty (bondGraph l.2 ≃g bondGraph l'.2)) ∧
    ∀ l ∈ fourParticleDiagrams, #{G : SimpleGraph (Fin 4) | Nonempty (bondGraph l.2 ≃g G)} = l.1 := by
  sorry

open scoped Classical in
/-- **The diagrams of five particles** (`V:cluster-integrals`), p. 14 and Fig. 6: an irreducible graph on
five particles has exactly one of the ten diagrams, and each diagram belongs to the given number of
graphs, which is the factor of its cluster integral in equation (13). -/
theorem fiveParticle_diagrams :
    (∀ G : SimpleGraph (Fin 5), G.IsTwoConnectedOn univ ↔
      ∃ l ∈ fiveParticleDiagrams, Nonempty (bondGraph l.2 ≃g G)) ∧
    (fiveParticleDiagrams.Pairwise fun l l' ↦ IsEmpty (bondGraph l.2 ≃g bondGraph l'.2)) ∧
    ∀ l ∈ fiveParticleDiagrams, #{G : SimpleGraph (Fin 5) | Nonempty (bondGraph l.2 ≃g G)} = l.1 := by
  sorry

end Metropolis1953
