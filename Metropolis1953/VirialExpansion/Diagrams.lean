module

public import ClusterExpansion.Graph.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Permutation
public import Metropolis1953.Defs

/-! # Section V: the diagrams

The irreducible cluster integrals belong to the two-connected graphs: `k` bonds between `i`
particles that keep them together when any one is taken away. Fig. 6 shows the different diagrams.
-/

@[expose] public section

namespace Metropolis1953

open Finset

/-- The graph with the given bonds. -/
def bondGraph {n : ℕ} (bonds : List (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | ∃ b ∈ bonds, e = s(b.1, b.2)}

/-- The diagrams with four particles in Fig. 6, with the numbers of the ways to number their
particles. -/
def fourParticleDiagrams : List (ℕ × List (Fin 4 × Fin 4)) :=
  [(3, [(0, 1), (1, 2), (2, 3), (3, 0)]), (6, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]),
    (1, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)])]

/-- The diagrams with five particles in Fig. 6, in the order of equation (13), with the numbers of
the ways to number their particles. -/
def fiveParticleDiagrams : List (ℕ × List (Fin 5 × Fin 5)) :=
  [(12, pentagon), (60, (4, 2) :: pentagon), (10, threePaths), (30, (0, 3) :: (4, 2) :: pentagon),
    (60, (0, 3) :: (0, 2) :: pentagon), (10, (0, 2) :: threePaths),
    (30, (0, 3) :: (0, 2) :: (4, 2) :: pentagon), (15, (4, 1) :: (0, 3) :: (0, 2) :: pentagon),
    (10, (4, 1) :: (0, 3) :: (0, 2) :: (4, 2) :: pentagon),
    (1, (4, 1) :: (0, 3) :: (0, 2) :: (4, 2) :: (1, 3) :: pentagon)]

/-- The place of the pair of `a` and `b` in the list `01, 02, 12, 03, 13, 23, 04, …`. -/
private def place (a b : ℕ) : ℕ := if a < b then b * (b - 1) / 2 + a else a * (a - 1) / 2 + b

/-- The number whose binary digits `1` are at the places in the list. -/
private def bits (l : List ℕ) : ℕ := l.foldr (fun i m ↦ 2 ^ i ||| m) 0

/-- The number of a list of bonds: its binary digits `1` are at the places of the bonds. -/
private def mask {n : ℕ} (l : List (Fin n × Fin n)) : ℕ := bits (l.map fun b ↦ place b.1 b.2)

/-- For each particle that is taken away, or none, and each division of the others into two sets,
the number of the bonds between the two sets. -/
private def cutMasks (n : ℕ) : List ℕ :=
  (none :: (List.finRange n).map some).flatMap fun v ↦
    ((List.finRange n).filter (some · ≠ v)).sublists'.map fun A ↦
      mask (A ×ˢ ((List.finRange n).filter (some · ≠ v)).filter (· ∉ A))

/-- The number with the bits at the numbers of the images of the bonds under the permutations. -/
private def orbit {n : ℕ} (bonds : List (Fin n × Fin n)) : ℕ :=
  bits ((List.finRange n).permutations'.map fun p ↦
    mask (bonds.map fun b ↦ (p.getD b.1 b.1, p.getD b.2 b.2)))

/-- The test for a two-connected graph. -/
private def test (n m : ℕ) : Bool := (cutMasks n).all fun c ↦ c == 0 || m &&& c != 0

private theorem testBit_bits (l : List ℕ) (i : ℕ) : (bits l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [bits]
  | cons a l ih =>
    have : bits (a :: l) = 2 ^ a ||| bits l := rfl
    rw [this, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, List.mem_cons,
      decide_eq_true_eq, eq_comm]

private theorem testBit_mask {n : ℕ} (l : List (Fin n × Fin n)) (i : ℕ) :
    (mask l).testBit i = true ↔ ∃ b ∈ l, place b.1 b.2 = i := by
  simp [mask, testBit_bits]

/-- The places of the pairs of `n` particles are different, and less than `E`. -/
private def PlaceSpec (n E : ℕ) : Prop := ∀ a b : Fin n, a ≠ b → place a b < E ∧
  ∀ c d : Fin n, c ≠ d → place a b = place c d → s(a, b) = s(c, d)

private theorem place_comm {a b : ℕ} (h : a ≠ b) : place a b = place b a := by
  unfold place
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_left h, ite_eq_right h.asymm]
  · rw [ite_eq_left h, ite_eq_right h.asymm]

open scoped Classical in
/-- The number of a graph: that of the list of its bonds. -/
private noncomputable def code {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  mask ((List.finRange n ×ˢ List.finRange n).filter fun b ↦ G.Adj b.1 b.2)

variable {n E : ℕ}

private theorem testBit_code (hE : PlaceSpec n E) (G : SimpleGraph (Fin n)) {a b : Fin n}
    (hab : a ≠ b) : (code G).testBit (place a b) = true ↔ G.Adj a b := by
  rw [code, testBit_mask]
  constructor
  · rintro ⟨⟨c, d⟩, hcd, h⟩
    have hadj : G.Adj c d := by simpa using hcd
    have := (hE c d hadj.ne).2 a b hab h
    rwa [← SimpleGraph.mem_edgeSet, ← this]
  · intro h
    exact ⟨(a, b), by simpa using h, rfl⟩

private theorem code_lt (hE : PlaceSpec n E) (G : SimpleGraph (Fin n)) : code G < 2 ^ E := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi ↦ ?_
  rw [← Bool.not_eq_true, code, testBit_mask]
  rintro ⟨⟨c, d⟩, hcd, h⟩
  have hadj : G.Adj c d := by simpa using hcd
  have := (hE c d hadj.ne).1
  dsimp only at h
  lia

private theorem code_injective (hE : PlaceSpec n E) :
    Function.Injective (code : SimpleGraph (Fin n) → ℕ) := by
  intro G H h
  ext a b
  by_cases hab : a = b
  · simp [hab]
  · rw [← testBit_code hE G hab, h, testBit_code hE H hab]

private theorem code_eq {G : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)}
    (hl : ∀ b ∈ l, b.1 ≠ b.2) (h : ∀ a b, G.Adj a b ↔ ∃ c ∈ l, s(a, b) = s(c.1, c.2)) :
    code G = mask l := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Bool.eq_iff_iff, code, testBit_mask, testBit_mask]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    have hadj : G.Adj a b := by simpa using hab
    obtain ⟨c, hc, hs⟩ := (h a b).mp hadj
    refine ⟨c, hc, ?_⟩
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, place_comm (Fin.val_ne_of_ne (hl c hc))]
  · rintro ⟨⟨a, b⟩, hc, rfl⟩
    exact ⟨(a, b), by simpa using (h a b).mpr ⟨(a, b), hc, rfl⟩, rfl⟩

private theorem bondGraph_adj {l : List (Fin n × Fin n)} (hl : ∀ b ∈ l, b.1 ≠ b.2) (a b : Fin n) :
    (bondGraph l).Adj a b ↔ ∃ c ∈ l, s(a, b) = s(c.1, c.2) := by
  rw [bondGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, and_iff_left_of_imp]
  rintro ⟨c, hc, hs⟩ rfl
  rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hl c hc (h1.symm.trans h2)
  · exact hl c hc (h2.symm.trans h1)

/-- `orbit l` has its bits at the numbers of the graphs that are isomorphic to the graph with the
bonds `l`. -/
private theorem testBit_orbit {l : List (Fin n × Fin n)}
    (hl : ∀ b ∈ l, b.1 ≠ b.2) (m : ℕ) : (orbit l).testBit m = true ↔
      ∃ G : SimpleGraph (Fin n), code G = m ∧ Nonempty (bondGraph l ≃g G) := by
  have key : ∀ σ : Equiv.Perm (Fin n), code ((bondGraph l).map σ) =
      mask (l.map fun b ↦ (σ b.1, σ b.2)) := by
    intro σ
    refine code_eq ?_ fun a b ↦ ?_
    · simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ b hb rfl
      exact σ.injective.ne (hl b hb)
    · obtain ⟨a, rfl⟩ := σ.surjective a
      obtain ⟨b, rfl⟩ := σ.surjective b
      rw [show ((bondGraph l).map σ).Adj (σ a) (σ b) ↔ (bondGraph l).Adj a b from
        (SimpleGraph.Iso.map σ (bondGraph l)).map_adj_iff, bondGraph_adj hl]
      simp only [List.mem_map, exists_exists_and_eq_and]
      refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
      rw [← Sym2.map_mk, ← Sym2.map_mk, (Sym2.map.injective σ.injective).eq_iff]
  rw [orbit, testBit_bits, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [List.mem_permutations'] at hp
    have hlen : p.length = n := by simpa using hp.length_eq
    have hnd : p.Nodup := hp.nodup_iff.mpr (List.nodup_finRange n)
    have hinj : Function.Injective fun a : Fin n ↦ p[a.val]'(hlen.symm ▸ a.isLt) := by
      intro a b hab
      exact Fin.ext ((hnd.getElem_inj_iff).mp hab)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
    have hσ : ∀ a b : Fin n, p.getD a b = σ a := fun a b ↦ by
      simp [List.getD, σ, hlen]
    refine ⟨(bondGraph l).map σ, ?_, ⟨SimpleGraph.Iso.map σ _⟩⟩
    rw [key]
    simp only [hσ]
  · rintro ⟨G, rfl, ⟨φ⟩⟩
    have hG : G = (bondGraph l).map φ.toEquiv := by
      ext a b
      obtain ⟨a, rfl⟩ := φ.surjective a
      obtain ⟨b, rfl⟩ := φ.surjective b
      rw [φ.map_adj_iff]
      exact (SimpleGraph.Iso.map φ.toEquiv (bondGraph l)).map_adj_iff.symm
    refine ⟨(List.finRange n).map φ.toEquiv, List.mem_permutations'.mpr
      (Equiv.Perm.map_finRange_perm _), ?_⟩
    rw [congrArg code hG, key]
    congr 1
    refine List.map_congr_left fun b _ ↦ ?_
    simp [List.getD_eq_getElem?_getD]

private theorem mask_eq_zero_iff (l : List (Fin n × Fin n)) : mask l = 0 ↔ l = [] := by
  constructor
  · intro h
    refine List.eq_nil_iff_forall_not_mem.mpr fun b hb ↦ ?_
    have := (testBit_mask l (place b.1 b.2)).mpr ⟨b, hb, rfl⟩
    simp [h] at this
  · rintro rfl; rfl

private theorem code_land_mask (hE : PlaceSpec n E) (G : SimpleGraph (Fin n))
    {l : List (Fin n × Fin n)} (hl : ∀ b ∈ l, b.1 ≠ b.2) :
    code G &&& mask l ≠ 0 ↔ ∃ b ∈ l, G.Adj b.1 b.2 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_mask] at hi
    obtain ⟨h1, b, hb, rfl⟩ := hi
    exact ⟨b, hb, (testBit_code hE G (hl b hb)).mp h1⟩
  · rintro ⟨b, hb, h⟩ h0
    have : (code G &&& mask l).testBit (place b.1 b.2) = true := by
      rw [Nat.testBit_and, Bool.and_eq_true, testBit_mask]
      exact ⟨(testBit_code hE G (hl b hb)).mpr h, b, hb, rfl⟩
    simp [h0] at this

/-- A graph on a nonempty set of points connects them if and only if every division of the set into
two nonempty parts has an edge between them. -/
private theorem isConnectedOn_iff_cut {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) :
    G.IsConnectedOn S ↔ (∀ ⦃x y⦄, G.Adj x y → x ∈ S) ∧ S.Nonempty ∧
      ∀ A ⊆ S, A.Nonempty → (S \ A).Nonempty → ∃ a ∈ A, ∃ b ∈ S \ A, G.Adj a b := by
  refine and_congr_right fun hS ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro h A hA ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨p⟩ := h x (hA hx) y (mem_sdiff.mp hy).1
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (A : Set V) hx (mem_sdiff.mp hy).2
    exact ⟨d.fst, hd1, d.snd, mem_sdiff.mpr ⟨hS d.adj.symm, hd2⟩, d.adj⟩
  · intro h x hx y hy
    classical
    by_contra hxy
    obtain ⟨a, ha, b, hb, hab⟩ := h {z ∈ S | G.Reachable x z} (filter_subset _ _)
      ⟨x, mem_filter.mpr ⟨hx, SimpleGraph.Reachable.refl x⟩⟩
      ⟨y, mem_sdiff.mpr ⟨hy, fun h ↦ hxy (mem_filter.mp h).2⟩⟩
    have hb' := mem_sdiff.mp hb
    exact hb'.2 (mem_filter.mpr ⟨hb'.1, (mem_filter.mp ha).2.trans hab.reachable⟩)

private theorem isTwoConnectedOn_iff_cut (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    G.IsTwoConnectedOn univ ↔ ∀ v : Option (Fin n), ∀ A : Finset (Fin n), (∀ a ∈ A, some a ≠ v) →
      A.Nonempty → (∃ b ∉ A, some b ≠ v) → ∃ a ∈ A, ∃ b ∉ A, some b ≠ v ∧ G.Adj a b := by
  have hn' : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hadj : ∀ v x y, (G.deleteIncidenceSet v).Adj x y ↔ G.Adj x y ∧ x ≠ v ∧ y ≠ v := by
    intro v x y
    rw [SimpleGraph.deleteIncidenceSet_adj]
  rw [SimpleGraph.IsTwoConnectedOn, card_univ, Fintype.card_fin, and_iff_right hn,
    isConnectedOn_iff_cut, Option.forall]
  refine and_congr ?_ (forall_congr' fun v ↦ ?_)
  · simp [Finset.Nonempty, subset_iff]
  · rw [isConnectedOn_iff_cut, imp_iff_right (mem_univ v)]
    simp only [hadj, mem_erase, mem_univ, and_true, ne_eq, Option.some.injEq]
    have hne : (univ.erase v).Nonempty := by
      obtain ⟨w, hw⟩ := exists_ne v
      exact ⟨w, by simpa using hw⟩
    constructor
    · rintro ⟨-, -, h⟩ A hA hA0 ⟨b, hb, hbv⟩
      obtain ⟨a, ha, b, hb, hab⟩ := h A (fun a ha ↦ by simpa using hA a ha) hA0
        ⟨b, by simpa using ⟨hbv, hb⟩⟩
      exact ⟨a, ha, b, (mem_sdiff.mp hb).2, hab.2.2, hab.1⟩
    · intro h
      refine ⟨fun x y hxy ↦ hxy.2.1, hne, fun A hA hA0 ⟨b, hb⟩ ↦ ?_⟩
      have hAv : ∀ a ∈ A, ¬ a = v := fun a ha ↦ (mem_erase.mp (hA ha)).1
      have hb' := mem_sdiff.mp hb
      obtain ⟨a, ha, b, hb, hbv, hab⟩ := h A hAv hA0 ⟨b, hb'.2, (mem_erase.mp hb'.1).1⟩
      exact ⟨a, ha, b, by simpa using ⟨hbv, hb⟩, hab, hAv a ha, hbv⟩

private theorem test_iff (hE : PlaceSpec n E) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    test n (code G) = true ↔ G.IsTwoConnectedOn univ := by
  rw [isTwoConnectedOn_iff_cut hn, test, List.all_eq_true]
  simp only [cutMasks, List.mem_flatMap, List.mem_map, List.mem_sublists', Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne]
  have hv : ∀ v : Option (Fin n), v ∈ none :: (List.finRange n).map some := by
    rintro (_ | v) <;> simp
  have hne : ∀ (A B : List (Fin n)), ∀ b ∈ A ×ˢ B.filter (· ∉ A), b.1 ≠ b.2 := by
    rintro A B ⟨a, b⟩ hab (rfl : a = b)
    have h := List.pair_mem_product.mp hab
    exact of_decide_eq_true (List.mem_filter.mp h.2).2 h.1
  constructor
  · rintro h v A hA ⟨a, ha⟩ ⟨b, hb, hbv⟩
    set r := (List.finRange n).filter (some · ≠ v) with hr
    have h1 := h _ ⟨v, hv v, r.filter (· ∈ A), List.filter_sublist, rfl⟩
    rw [mask_eq_zero_iff, code_land_mask hE G (hne _ _)] at h1
    have hmem : ∀ a, a ∈ r.filter (· ∈ A) ↔ a ∈ A := by
      intro a
      simp only [hr, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        and_iff_right_iff_imp]
      exact hA a
    have hmem' : ∀ b, b ∈ r.filter (· ∉ r.filter (· ∈ A)) ↔ b ∉ A ∧ some b ≠ v := by
      intro b
      rw [List.mem_filter, decide_eq_true_eq, hmem, hr]
      simp [and_comm]
    rcases h1 with h1 | ⟨⟨a, b⟩, hab, h1⟩
    · have : (a, b) ∈ r.filter (· ∈ A) ×ˢ r.filter (· ∉ r.filter (· ∈ A)) :=
        List.pair_mem_product.mpr ⟨(hmem a).mpr ha, (hmem' b).mpr ⟨hb, hbv⟩⟩
      rw [h1] at this
      simp at this
    · have h2 := List.pair_mem_product.mp hab
      exact ⟨a, (hmem a).mp h2.1, b, ((hmem' b).mp h2.2).1, ((hmem' b).mp h2.2).2, h1⟩
  · rintro h _ ⟨v, -, A, hA, rfl⟩
    set r := (List.finRange n).filter (some · ≠ v) with hr
    rw [mask_eq_zero_iff, code_land_mask hE G (hne _ _), or_iff_not_imp_left]
    intro h0
    obtain ⟨⟨a, b⟩, hab⟩ := List.exists_mem_of_ne_nil _ h0
    have h2 := List.pair_mem_product.mp hab
    have hrv : ∀ b, b ∈ r ↔ some b ≠ v := by simp [hr]
    have h3 : b ∈ r ∧ b ∉ A := by simpa using h2.2
    obtain ⟨a, ha, b, hb, hbv, hadj⟩ := h v A.toFinset
      (fun a ha ↦ (hrv a).mp (hA.subset (List.mem_toFinset.mp ha)))
      ⟨a, List.mem_toFinset.mpr h2.1⟩ ⟨b, by simpa using h3.2, (hrv b).mp h3.1⟩
    refine ⟨(a, b), List.pair_mem_product.mpr ⟨List.mem_toFinset.mp ha, ?_⟩, hadj⟩
    simpa using ⟨(hrv b).mpr hbv, by simpa using hb⟩

open scoped Classical in
/-- The diagrams of a list are the irreducible graphs, are different, and belong to the given
numbers of graphs, if this is so for the numbers of the graphs. -/
private theorem diagrams_of_test (hE : PlaceSpec n E) (hn : 2 ≤ n)
    {L : List (ℕ × List (Fin n × Fin n))} (hL : ∀ l ∈ L, ∀ b ∈ l.2, b.1 ≠ b.2)
    (h1 : ((List.range (2 ^ E)).all fun m ↦
      test n m == L.any fun l ↦ (orbit l.2).testBit m) = true)
    (h2 : L.Pairwise fun l l' ↦ (orbit l.2).testBit (mask l'.2) = false)
    (h3 : ∀ l ∈ L, ((List.range (2 ^ E)).filter fun m ↦ (orbit l.2).testBit m).length = l.1) :
    (∀ G : SimpleGraph (Fin n), G.IsTwoConnectedOn univ ↔
      ∃ l ∈ L, Nonempty (bondGraph l.2 ≃g G)) ∧
    (L.Pairwise fun l l' ↦ IsEmpty (bondGraph l.2 ≃g bondGraph l'.2)) ∧
    ∀ l ∈ L, #{G : SimpleGraph (Fin n) | Nonempty (bondGraph l.2 ≃g G)} = l.1 := by
  have key : ∀ l ∈ L, ∀ G : SimpleGraph (Fin n),
      (orbit l.2).testBit (code G) = true ↔ Nonempty (bondGraph l.2 ≃g G) := by
    intro l hl G
    rw [testBit_orbit (hL l hl)]
    constructor
    · rintro ⟨H, hH, h⟩
      rwa [← code_injective hE hH]
    · exact fun h ↦ ⟨G, rfl, h⟩
  refine ⟨fun G ↦ ?_, ?_, fun l hl ↦ ?_⟩
  · have := List.all_eq_true.mp h1 (code G) (List.mem_range.mpr (code_lt hE G))
    rw [beq_iff_eq] at this
    rw [← test_iff hE hn, this, List.any_eq_true]
    exact exists_congr fun l ↦ and_congr_right fun hl ↦ key l hl G
  · refine h2.imp_of_mem fun {l l'} hl hl' h ↦ ?_
    rw [← not_nonempty_iff, ← key l hl, code_eq (hL l' hl') (bondGraph_adj (hL l' hl')), h]
    simp
  · rw [← h3 l hl, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
      ← card_image_of_injective _ (code_injective hE)]
    congr 1
    ext m
    simp only [mem_image, mem_filter, mem_univ, true_and, List.toFinset_filter, List.toFinset_range,
      mem_range, testBit_orbit (hL l hl)]
    constructor
    · rintro ⟨G, hG, rfl⟩
      exact ⟨code_lt hE G, G, rfl, hG⟩
    · rintro ⟨-, G, rfl, hG⟩
      exact ⟨G, hG, rfl⟩

private theorem placeSpec_two : PlaceSpec 2 1 := by unfold PlaceSpec; decide +kernel
private theorem placeSpec_three : PlaceSpec 3 3 := by unfold PlaceSpec; decide +kernel
private theorem placeSpec_four : PlaceSpec 4 6 := by unfold PlaceSpec; decide +kernel
private theorem placeSpec_five : PlaceSpec 5 10 := by unfold PlaceSpec; decide +kernel

/-- The diagram of two particles is the single bond: it is the only irreducible one. -/
theorem twoParticle_diagram (G : SimpleGraph (Fin 2)) :
    G.IsTwoConnectedOn univ ↔ G = bondGraph [(0, 1)] := by
  have hl : ∀ b ∈ [((0 : Fin 2), (1 : Fin 2))], b.1 ≠ b.2 := by decide
  have h : ∀ m < 2 ^ 1, test 2 m = true ↔ m = mask [((0 : Fin 2), (1 : Fin 2))] := by
    decide +kernel
  rw [← test_iff placeSpec_two le_rfl, h _ (code_lt placeSpec_two G),
    ← code_eq hl (bondGraph_adj hl), (code_injective placeSpec_two).eq_iff]

/-- **The diagram of three particles** (`V:cluster-integrals`), p. 14: the triangle is the only
irreducible one. -/
theorem threeParticle_diagram (G : SimpleGraph (Fin 3)) :
    G.IsTwoConnectedOn univ ↔ G = bondGraph [(0, 1), (1, 2), (2, 0)] := by
  have hl : ∀ b ∈ [((0 : Fin 3), (1 : Fin 3)), (1, 2), (2, 0)], b.1 ≠ b.2 := by decide
  have h : ∀ m < 2 ^ 3, test 3 m = true ↔
      m = mask [((0 : Fin 3), (1 : Fin 3)), (1, 2), (2, 0)] := by decide +kernel
  rw [← test_iff placeSpec_three (by lia), h _ (code_lt placeSpec_three G),
    ← code_eq hl (bondGraph_adj hl), (code_injective placeSpec_three).eq_iff]

open scoped Classical in
/-- **The diagrams of four particles** (`V:cluster-integrals`), p. 14 and Fig. 6: an irreducible
graph on four particles has exactly one of the three diagrams, and each diagram belongs to the given
number of graphs. -/
theorem fourParticle_diagrams :
    (∀ G : SimpleGraph (Fin 4), G.IsTwoConnectedOn univ ↔
      ∃ l ∈ fourParticleDiagrams, Nonempty (bondGraph l.2 ≃g G)) ∧
    (fourParticleDiagrams.Pairwise fun l l' ↦ IsEmpty (bondGraph l.2 ≃g bondGraph l'.2)) ∧
    ∀ l ∈ fourParticleDiagrams, #{G : SimpleGraph (Fin 4) | Nonempty (bondGraph l.2 ≃g G)} = l.1 :=
  diagrams_of_test placeSpec_four (by lia) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

open scoped Classical in
/-- **The diagrams of five particles** (`V:cluster-integrals`), p. 14 and Fig. 6: an irreducible
graph on five particles has exactly one of the ten diagrams, and each diagram belongs to the given
number of graphs, which is, up to the sign, the factor of its cluster integral in equation (13). -/
theorem fiveParticle_diagrams :
    (∀ G : SimpleGraph (Fin 5), G.IsTwoConnectedOn univ ↔
      ∃ l ∈ fiveParticleDiagrams, Nonempty (bondGraph l.2 ≃g G)) ∧
    (fiveParticleDiagrams.Pairwise fun l l' ↦ IsEmpty (bondGraph l.2 ≃g bondGraph l'.2)) ∧
    ∀ l ∈ fiveParticleDiagrams, #{G : SimpleGraph (Fin 5) | Nonempty (bondGraph l.2 ≃g G)} = l.1 :=
  diagrams_of_test placeSpec_five (by lia) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end Metropolis1953
