module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Metropolis1953.External.Mayer1940.RigidDisks
public import Metropolis1953.VirialExpansion.Diagrams

/-! # Section V: the cluster integrals

The integrals `A_{i,k}` as volumes, for any diameter and by trials with random positions, and the
irreducible integrals of Mayer's theory as sums of them. -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory ProbabilityTheory

/-- The bond condition: the points `u` and `v` of the plane are at a distance less than `d`. -/
private def Near (d : ℝ) (u v : Fin 2 → ℝ) : Prop := √(∑ k, (u k - v k) ^ 2) < d

private theorem Near.symm {d : ℝ} {u v : Fin 2 → ℝ} (h : Near d u v) : Near d v u := by
  unfold Near at *
  simpa only [sub_sq_comm] using h

private theorem near_self {d : ℝ} (hd : 0 < d) (u : Fin 2 → ℝ) : Near d u u := by
  simpa [Near] using hd

private theorem near_sub_right {d : ℝ} (u v w : Fin 2 → ℝ) :
    Near d (u - w) (v - w) ↔ Near d u v := by
  simp [Near]

private theorem near_smul {d : ℝ} (hd : 0 < d) (u v : Fin 2 → ℝ) :
    Near d (d • u) (d • v) ↔ Near 1 u v := by
  have : √(∑ k, ((d • u) k - (d • v) k) ^ 2) = d * √(∑ k, (u k - v k) ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow]
    rw [← mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq hd.le]
  rw [Near, this, ← lt_div_iff₀' hd, div_self hd.ne', Near]

private theorem measurableSet_near {α : Type*} [MeasurableSpace α] (d : ℝ) {f g : α → Fin 2 → ℝ}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet {x | Near d (f x) (g x)} :=
  measurableSet_lt (by fun_prop) measurable_const

variable {n : ℕ}

/-- The positions of the particles `0, …, n`, with the particle `0` at the origin. -/
private def positions (y : Fin n → Fin 2 → ℝ) : Fin (n + 1) → Fin 2 → ℝ := Fin.cons 0 y

@[simp] private theorem positions_zero (y : Fin n → Fin 2 → ℝ) : positions y 0 = 0 := rfl

@[simp] private theorem positions_succ (y : Fin n → Fin 2 → ℝ) (i : Fin n) :
    positions y i.succ = y i := rfl

private theorem positions_smul (c : ℝ) (y : Fin n → Fin 2 → ℝ) :
    positions (c • y) = c • positions y := by
  ext i k
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

private theorem positions_add (y z : Fin n → Fin 2 → ℝ) :
    positions (y + z) = positions y + positions z := by
  ext i k
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

private theorem measurable_positions (i : Fin (n + 1)) :
    Measurable fun y : Fin n → Fin 2 → ℝ ↦ positions y i := by
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · exact measurable_const
  · exact measurable_pi_apply i

/-! ### Bonds and graphs -/

/-- The positions for which the bonds of the graph `G` are established. -/
private def region (G : SimpleGraph (Fin (n + 1))) : Set (Fin n → Fin 2 → ℝ) :=
  {y | ∀ i j, G.Adj i j → Near 1 (positions y i) (positions y j)}

private theorem measurableSet_region (G : SimpleGraph (Fin (n + 1))) :
    MeasurableSet (region G) := by
  unfold region
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_near _ (measurable_positions i) (measurable_positions j)

private theorem bonds_iff (b : List (Fin (n + 1) × Fin (n + 1))) (x : Fin (n + 1) → Fin 2 → ℝ) :
    (∀ c ∈ b, Near 1 (x c.1) (x c.2)) ↔ ∀ i j, (bondGraph b).Adj i j → Near 1 (x i) (x j) := by
  constructor
  · intro h i j hij
    obtain ⟨⟨c, hc, hs⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hij
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact h c hc
    · rw [h1, h2]; exact (h c hc).symm
  · intro h c hc
    by_cases hne : c.1 = c.2
    · rw [hne]; exact near_self one_pos _
    · exact h _ _ ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨c, hc, rfl⟩, hne⟩)

private theorem bondedVolume_eq (b : List (Fin (n + 1) × Fin (n + 1))) :
    bondedVolume n b = volume.real (region (bondGraph b)) / Real.pi ^ n := by
  have : region (bondGraph b) = {y : Fin n → Fin 2 → ℝ | ∀ c ∈ b,
      Near 1 (positions y c.1) (positions y c.2)} := by
    ext y
    exact (bonds_iff b (positions y)).symm
  rw [this]
  rfl

/-- The positions relative to the particle `σ 0`, after the permutation `σ` of the particles. -/
private def relabel (σ : Equiv.Perm (Fin (n + 1))) :
    (Fin n → Fin 2 → ℝ) →ₗ[ℝ] (Fin n → Fin 2 → ℝ) where
  toFun y i := positions y (σ i.succ) - positions y (σ 0)
  map_add' y z := by
    ext i k
    simp only [positions_add, Pi.add_apply, Pi.sub_apply]
    ring
  map_smul' c y := by
    ext i k
    simp only [positions_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem positions_relabel (σ : Equiv.Perm (Fin (n + 1))) (y : Fin n → Fin 2 → ℝ)
    (i : Fin (n + 1)) : positions (relabel σ y) i = positions y (σ i) - positions y (σ 0) := by
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp
  · rfl

private theorem relabel_mul (σ τ : Equiv.Perm (Fin (n + 1))) :
    relabel (σ * τ) = relabel τ ∘ₗ relabel σ := by
  refine LinearMap.ext fun y ↦ funext fun i ↦ ?_
  change positions y ((σ * τ) i.succ) - positions y ((σ * τ) 0) =
    positions (relabel σ y) (τ i.succ) - positions (relabel σ y) (τ 0)
  rw [positions_relabel, positions_relabel, sub_sub_sub_cancel_right]
  rfl

private theorem relabel_pow (σ : Equiv.Perm (Fin (n + 1))) (m : ℕ) :
    relabel (σ ^ m) = relabel σ ^ m := by
  induction m with
  | zero =>
    refine LinearMap.ext fun y ↦ funext fun i ↦ ?_
    change positions y i.succ - positions y 0 = y i
    simp
  | succ m ih => rw [pow_succ, relabel_mul, ih, pow_succ']; rfl

/-- The change to the positions relative to another particle preserves the volume: it has a finite
order, so that its determinant is `1` or `-1`. -/
private theorem abs_det_relabel (σ : Equiv.Perm (Fin (n + 1))) :
    |LinearMap.det (relabel σ)| = 1 := by
  have h : relabel σ ^ orderOf σ = 1 := by
    rw [← relabel_pow, pow_orderOf_eq_one, ← pow_zero σ, relabel_pow, pow_zero]
  have h' := congrArg (fun f ↦ |LinearMap.det f|) h
  simp only [map_pow, map_one, abs_pow, abs_one] at h'
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (orderOf_pos σ).ne').mp h'

private theorem volume_region_congr {G H : SimpleGraph (Fin (n + 1))} (φ : G ≃g H) :
    volume (region G) = volume (region H) := by
  have hpre : relabel φ.toEquiv ⁻¹' region G = region H := by
    ext y
    simp only [region, Set.mem_preimage, Set.mem_ofPred_eq, positions_relabel, near_sub_right]
    constructor
    · intro h i j hij
      obtain ⟨i, rfl⟩ := φ.surjective i
      obtain ⟨j, rfl⟩ := φ.surjective j
      exact h i j (φ.map_adj_iff.mp hij)
    · exact fun h i j hij ↦ h _ _ (φ.map_adj_iff.mpr hij)
  have hdet := abs_det_relabel φ.toEquiv
  have h0 : LinearMap.det (relabel φ.toEquiv) ≠ 0 := by
    intro h
    simp [h] at hdet
  rw [← hpre, Measure.addHaar_preimage_linearMap volume h0, abs_inv, hdet]
  simp

/-- **The cluster integral for the diameter `d`** (`V:cluster-integrals`), p. 14: the volume for
which the bonds are established, with one particle fixed, divided by `(π d²)ⁿ`, does not depend on
`d`. The paper writes the integral over the positions of all the particles; one of them has to be
fixed for this normalization. -/
theorem bondedVolume_diameter {n : ℕ} (bonds : List (Fin (n + 1) × Fin (n + 1)))
    {d : ℝ} (hd : 0 < d) :
    volume.real {y : Fin n → Fin 2 → ℝ | ∀ b ∈ bonds,
      √(∑ k, ((Fin.cons 0 y : Fin (n + 1) → Fin 2 → ℝ) b.1 k -
        (Fin.cons 0 y : Fin (n + 1) → Fin 2 → ℝ) b.2 k) ^ 2) < d} / (Real.pi * d ^ 2) ^ n =
      bondedVolume n bonds := by
  change volume.real {y : Fin n → Fin 2 → ℝ | ∀ b ∈ bonds,
      Near d (positions y b.1) (positions y b.2)} / _ =
    volume.real {y : Fin n → Fin 2 → ℝ | ∀ b ∈ bonds,
      Near 1 (positions y b.1) (positions y b.2)} / _
  have hpre : (d • ·) ⁻¹' {y : Fin n → Fin 2 → ℝ | ∀ b ∈ bonds,
      Near d (positions y b.1) (positions y b.2)} =
      {y | ∀ b ∈ bonds, Near 1 (positions y b.1) (positions y b.2)} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, positions_smul, Pi.smul_apply, near_smul hd]
  have hfin : Module.finrank ℝ (Fin n → Fin 2 → ℝ) = 2 * n := by
    simp [Module.finrank_pi_fintype, mul_comm]
  have hpos := Real.pi_pos
  rw [← hpre, measureReal_def, measureReal_def, Measure.addHaar_preimage_smul volume hd.ne', hfin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity),
    mul_pow, ← pow_mul]
  field_simp

/-- The cluster integral depends only on the diagram: it is the same for two sets of bonds with
isomorphic graphs (`V:cluster-integrals`). -/
theorem bondedVolume_congr {n : ℕ} {b b' : List (Fin (n + 1) × Fin (n + 1))}
    (h : Nonempty (bondGraph b ≃g bondGraph b')) : bondedVolume n b = bondedVolume n b' := by
  obtain ⟨φ⟩ := h
  rw [bondedVolume_eq, bondedVolume_eq, measureReal_def, measureReal_def, volume_region_congr φ]

/-! ### The integration over an end particle -/

/-- The circle of radius one has the area `π`. -/
private theorem volume_near (v : Fin 2 → ℝ) :
    volume {u : Fin 2 → ℝ | Near 1 u v} = ENNReal.ofReal Real.pi := by
  have h : {u : Fin 2 → ℝ | Near 1 u v} =
      WithLp.toLp 2 ⁻¹' Metric.ball (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext u
    simp [Near, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]
  rw [h, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    measurableSet_ball.nullMeasurableSet]
  simp

/-- The positions `y` of the particles `0, …, n` such that those of the particles before the last
one are in `S`, and the last one is bound to a point that depends on the others. -/
private def leaf (S : Set (Fin n → Fin 2 → ℝ)) (f : (Fin n → Fin 2 → ℝ) → Fin 2 → ℝ) :
    Set (Fin (n + 1) → Fin 2 → ℝ) :=
  {y | (fun i ↦ y (Fin.castSucc i)) ∈ S ∧ Near 1 (y (Fin.last n)) (f fun i ↦ y (Fin.castSucc i))}

private theorem measurableSet_leaf {S : Set (Fin n → Fin 2 → ℝ)} (hS : MeasurableSet S)
    {f : (Fin n → Fin 2 → ℝ) → Fin 2 → ℝ} (hf : Measurable f) : MeasurableSet (leaf S f) := by
  have hm : Measurable fun (y : Fin (n + 1) → Fin 2 → ℝ) (i : Fin n) ↦ y (Fin.castSucc i) := by
    fun_prop
  exact (hm hS).inter (measurableSet_near 1 (measurable_pi_apply _) (hf.comp hm))

/-- The last particle contributes the factor `π` when it is bound to only one other point. -/
private theorem volume_leaf {S : Set (Fin n → Fin 2 → ℝ)} (hS : MeasurableSet S)
    {f : (Fin n → Fin 2 → ℝ) → Fin 2 → ℝ} (hf : Measurable f) :
    volume (leaf S f) = volume S * ENNReal.ofReal Real.pi := by
  have hT : MeasurableSet {p : (Fin 2 → ℝ) × (Fin n → Fin 2 → ℝ) | p.2 ∈ S ∧ Near 1 p.1 (f p.2)} :=
    (measurable_snd hS).inter (measurableSet_near 1 measurable_fst (hf.comp measurable_snd))
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin 2 → ℝ)
    (Fin.last n)).measure_preimage hT.nullMeasurableSet
  have hpre : MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin 2 → ℝ) (Fin.last n) ⁻¹'
      {p | p.2 ∈ S ∧ Near 1 p.1 (f p.2)} = leaf S f := by
    ext y
    have : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin 2 → ℝ) (Fin.last n)) y =
        (y (Fin.last n), fun i ↦ y (Fin.castSucc i)) := by
      refine Prod.ext rfl (funext fun i ↦ ?_)
      simp [Fin.init]
    rw [Set.mem_preimage, this]
    rfl
  rw [← hpre, h, Measure.volume_eq_prod, Measure.prod_apply_symm hT, mul_comm,
    ← lintegral_indicator_const hS]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ S
  · simp [hy, volume_near]
  · simp [hy]

/-- **The trials** (`V:trials`), p. 14. Particle 1 is at the origin, and particles 2, 3, 4 and 5 are
put down at random, subject to `f₁₂ = f₂₃ = f₃₄ = f₁₅ = 1`. The probability of `f₄₅ = 1`, to which
the fraction of the trials tends, is `A₅,₅`. The particles are numbered from zero here. -/
theorem trials :
    (volume[|{y : Fin 4 → Fin 2 → ℝ | ∀ b ∈ [((0 : Fin 5), (1 : Fin 5)), (1, 2), (2, 3), (0, 4)],
        √(∑ k, ((Fin.cons 0 y : Fin 5 → Fin 2 → ℝ) b.1 k -
          (Fin.cons 0 y : Fin 5 → Fin 2 → ℝ) b.2 k) ^ 2) < 1}]).real
      {y : Fin 4 → Fin 2 → ℝ | √(∑ k, ((Fin.cons 0 y : Fin 5 → Fin 2 → ℝ) 3 k -
        (Fin.cons 0 y : Fin 5 → Fin 2 → ℝ) 4 k) ^ 2) < 1} = bondedVolume 4 pentagon := by
  set S : Set (Fin 4 → Fin 2 → ℝ) := {y |
    ∀ b ∈ [((0 : Fin 5), (1 : Fin 5)), (1, 2), (2, 3), (0, 4)],
      Near 1 (positions y b.1) (positions y b.2)} with hSdef
  have hS : MeasurableSet S := by
    simp only [hSdef, Set.ofPred_forall]
    exact MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_near _ (measurable_positions _) (measurable_positions _)
  have hvol : volume S = ENNReal.ofReal Real.pi ^ 4 := by
    have m0 : Measurable fun _ : Fin 0 → Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ) := measurable_const
    have m1 : Measurable fun y : Fin 1 → Fin 2 → ℝ ↦ y 0 := measurable_pi_apply _
    have m2 : Measurable fun y : Fin 2 → Fin 2 → ℝ ↦ y 1 := measurable_pi_apply _
    have m3 : Measurable fun _ : Fin 3 → Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ) := measurable_const
    have s1 := measurableSet_leaf MeasurableSet.univ m0
    have s2 := measurableSet_leaf s1 m1
    have s3 := measurableSet_leaf s2 m2
    have hSl : S = leaf (leaf (leaf (leaf Set.univ fun _ ↦ 0) fun y ↦ y 0) fun y ↦ y 1)
        fun _ ↦ 0 := by
      ext y
      have hl : y ∈ leaf (leaf (leaf (leaf Set.univ fun _ ↦ 0) fun y ↦ y 0) fun y ↦ y 1)
          (fun _ ↦ 0) ↔ (((True ∧ Near 1 (y 0) 0) ∧ Near 1 (y 1) (y 0)) ∧ Near 1 (y 2) (y 1)) ∧
            Near 1 (y 3) 0 := Iff.rfl
      have hr : y ∈ S ↔ Near 1 0 (y 0) ∧ Near 1 (y 0) (y 1) ∧ Near 1 (y 1) (y 2) ∧
          Near 1 0 (y 3) := by
        simp only [hSdef, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, and_true]
        rfl
      rw [hl, hr]
      exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨⟨⟨⟨trivial, a.symm⟩, b.symm⟩, c.symm⟩, d.symm⟩,
        fun ⟨⟨⟨⟨_, a⟩, b⟩, c⟩, d⟩ ↦ ⟨a.symm, b.symm, c.symm, d.symm⟩⟩
    rw [hSl, volume_leaf s3 m3, volume_leaf s2 m2, volume_leaf s1 m1,
      volume_leaf MeasurableSet.univ m0, volume_pi, Measure.pi_univ]
    simp [pow_succ]
  change (volume[|S]).real {y | Near 1 (positions y 3) (positions y 4)} =
    volume.real {y : Fin 4 → Fin 2 → ℝ | ∀ b ∈ pentagon,
      Near 1 (positions y b.1) (positions y b.2)} / _
  have hinter : S ∩ {y | Near 1 (positions y 3) (positions y 4)} =
      {y | ∀ b ∈ pentagon, Near 1 (positions y b.1) (positions y b.2)} := by
    ext y
    simp only [hSdef, pentagon, Set.mem_inter_iff, Set.mem_ofPred_eq, List.forall_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun ⟨⟨a, b, c, d⟩, e⟩ ↦ ⟨a, b, c, e, d.symm⟩,
      fun ⟨a, b, c, e, d⟩ ↦ ⟨⟨a, b, c, d.symm⟩, e⟩⟩
  rw [measureReal_def, cond_apply hS, hinter, hvol, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal Real.pi_pos.le, measureReal_def, div_eq_inv_mul]

/-! ### The irreducible integrals -/

/-- The region of a connected graph is bounded, so that its volume is finite. -/
private theorem volume_region_ne_top {G : SimpleGraph (Fin (n + 1))} (hG : G.IsConnectedOn univ) :
    volume (region G) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : Fin n → Fin 2 → ℝ))
    (r := (n + 1 : ℕ))).ne (measure_mono fun y hy ↦ ?_)
  have hnear : ∀ u v : Fin 2 → ℝ, Near 1 u v → ‖u - v‖ ≤ 1 := by
    intro u v huv
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
    refine (Real.abs_le_sqrt ?_).trans huv.le
    exact single_le_sum (f := fun k ↦ (u k - v k) ^ 2) (fun i _ ↦ sq_nonneg _) (mem_univ k)
  have hwalk : ∀ {i j : Fin (n + 1)} (p : G.Walk i j),
      ‖positions y i - positions y j‖ ≤ p.length := by
    intro i j p
    induction p with
    | nil => simp
    | @cons u v w huv p ih =>
      calc ‖positions y u - positions y w‖
          ≤ ‖positions y u - positions y v‖ + ‖positions y v - positions y w‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 1 + p.length := add_le_add (hnear _ _ (hy _ _ huv)) ih
        _ = _ := by rw [SimpleGraph.Walk.length_cons]; push_cast; ring
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  obtain ⟨p, hp⟩ := (hG.2.2 i.succ (mem_univ _) 0 (mem_univ _)).exists_isPath
  have h := hwalk p
  rw [positions_succ, positions_zero, sub_zero] at h
  refine h.trans ?_
  have := hp.length_lt
  rw [Fintype.card_fin] at this
  exact_mod_cast this.le

open scoped Classical in
/-- The weight of a graph is `-1` for each bond when all the bonds are established, and `0`
otherwise. -/
private theorem weight_eq (G : SimpleGraph (Fin (n + 1))) (y : Fin n → Fin 2 → ℝ) :
    G.weight ((Mayer1940.rigidDisks 1).edge (positions y)) =
      (region G).indicator (fun _ ↦ (-1) ^ #G.edgeFinset) y := by
  have hf : ∀ i j, (Mayer1940.rigidDisks 1).edge (positions y) s(i, j) =
      if Near 1 (positions y i) (positions y j) then -1 else 0 := fun i j ↦
    Mayer1940.rigidDisks_apply 1 _
  rw [SimpleGraph.weight]
  by_cases hy : y ∈ region G
  · rw [Set.indicator_of_mem hy, ← prod_const]
    refine prod_congr rfl fun e he ↦ ?_
    induction e with | _ i j
    rw [hf, ite_eq_left (hy i j (by simpa using he))]
  · rw [Set.indicator_of_notMem hy]
    simp only [region, Set.mem_ofPred_eq, not_forall] at hy
    obtain ⟨i, j, hij, h⟩ := hy
    exact prod_eq_zero (i := s(i, j)) (by simpa using hij) (by rw [hf, ite_eq_right h])

open scoped Classical in
private theorem irreducibleIntegral_eq_sum (n : ℕ) :
    (Mayer1940.rigidDisks 1).irreducibleIntegral volume n =
      ∑ G : SimpleGraph (Fin (n + 1)) with G.IsTwoConnectedOn univ,
        (-1) ^ #G.edgeFinset * volume.real (region G) := by
  change ∫ y, ∑ G : SimpleGraph (Fin (n + 1)) with G.IsTwoConnectedOn univ,
    G.weight ((Mayer1940.rigidDisks 1).edge (positions y)) = _
  simp_rw [weight_eq]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun G _ ↦ ?_
    rw [integral_indicator_const _ (measurableSet_region G), smul_eq_mul, mul_comm]
  · intro G hG
    exact (integrable_indicator_iff (measurableSet_region G)).mpr
      (integrableOn_const (volume_region_ne_top (mem_filter.mp hG).2.2.1))

open scoped Classical in
/-- The number of the bonds of a diagram is the length of the list. -/
private theorem card_edgeFinset_bondGraph {l : List (Fin (n + 1) × Fin (n + 1))}
    (hl : (∀ b ∈ l, b.1 ≠ b.2) ∧ (l.map fun b ↦ s(b.1, b.2)).Nodup) :
    #(bondGraph l).edgeFinset = l.length := by
  rw [← List.length_map (f := fun b : Fin (n + 1) × Fin (n + 1) ↦ s(b.1, b.2)),
    ← List.toFinset_card_of_nodup hl.2]
  congr 1
  ext e
  rw [SimpleGraph.mem_edgeFinset, bondGraph, SimpleGraph.edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, -⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, hb, rfl⟩, by simpa using hl.1 b hb⟩

/-- The irreducible integral when only one graph is irreducible. -/
private theorem irreducibleIntegral_eq_single {l : List (Fin (n + 1) × Fin (n + 1))}
    (h : ∀ G : SimpleGraph (Fin (n + 1)), G.IsTwoConnectedOn univ ↔ G = bondGraph l)
    (hl : (∀ b ∈ l, b.1 ≠ b.2) ∧ (l.map fun b ↦ s(b.1, b.2)).Nodup) :
    (Mayer1940.rigidDisks 1).irreducibleIntegral volume n =
      Real.pi ^ n * ((-1) ^ l.length * bondedVolume n l) := by
  classical
  have hs : ({G | G.IsTwoConnectedOn univ} : Finset (SimpleGraph (Fin (n + 1)))) =
      {bondGraph l} := by
    ext G
    simp [h]
  rw [irreducibleIntegral_eq_sum, hs, sum_singleton, card_edgeFinset_bondGraph hl, bondedVolume_eq]
  field_simp

open scoped Classical in
/-- The irreducible integral as a sum over the diagrams, when each irreducible graph has exactly one
of the diagrams and each diagram belongs to the given number of graphs. -/
private theorem irreducibleIntegral_eq_diagrams {L : List (ℕ × List (Fin (n + 1) × Fin (n + 1)))}
    (h : (∀ G : SimpleGraph (Fin (n + 1)), G.IsTwoConnectedOn univ ↔
        ∃ l ∈ L, Nonempty (bondGraph l.2 ≃g G)) ∧
      (L.Pairwise fun l l' ↦ IsEmpty (bondGraph l.2 ≃g bondGraph l'.2)) ∧
      ∀ l ∈ L, #{G : SimpleGraph (Fin (n + 1)) | Nonempty (bondGraph l.2 ≃g G)} = l.1)
    (hL : ∀ l ∈ L, (∀ b ∈ l.2, b.1 ≠ b.2) ∧ (l.2.map fun b ↦ s(b.1, b.2)).Nodup) :
    (Mayer1940.rigidDisks 1).irreducibleIntegral volume n =
      Real.pi ^ n * (L.map fun l ↦ l.1 * (-1) ^ l.2.length * bondedVolume n l.2).sum := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [irreducibleIntegral_eq_sum, filter_congr fun G _ ↦ h1 G]
  clear h1
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.pairwise_cons] at h2
    have hor : ∀ G : SimpleGraph (Fin (n + 1)), (∃ l' ∈ l :: L, Nonempty (bondGraph l'.2 ≃g G)) ↔
        Nonempty (bondGraph l.2 ≃g G) ∨ ∃ l' ∈ L, Nonempty (bondGraph l'.2 ≃g G) := by
      intro G
      simp
    have hdisj : Disjoint ({G | Nonempty (bondGraph l.2 ≃g G)} : Finset (SimpleGraph (Fin (n + 1))))
        ({G | ∃ l' ∈ L, Nonempty (bondGraph l'.2 ≃g G)} : Finset _) := by
      rw [disjoint_filter]
      rintro G - ⟨φ⟩ ⟨l', hl', ⟨ψ⟩⟩
      exact (h2.1 l' hl').false (φ.trans ψ.symm)
    have hcard := card_edgeFinset_bondGraph (hL l List.mem_cons_self)
    have hterm : ∀ G ∈ ({G | Nonempty (bondGraph l.2 ≃g G)} : Finset (SimpleGraph (Fin (n + 1)))),
        (-1 : ℝ) ^ #G.edgeFinset * volume.real (region G) =
          Real.pi ^ n * ((-1) ^ l.2.length * bondedVolume n l.2) := by
      intro G hG
      obtain ⟨φ⟩ := (mem_filter.mp hG).2
      rw [← φ.card_edgeFinset_eq, hcard, measureReal_def, ← volume_region_congr φ, bondedVolume_eq,
        measureReal_def]
      field_simp
    rw [filter_congr fun G _ ↦ hor G, filter_or, sum_union hdisj, sum_congr rfl hterm, sum_const,
      h3 l List.mem_cons_self, ih (fun l' hl' ↦ hL l' (List.mem_cons_of_mem _ hl')) h2.2
        (fun l' hl' ↦ h3 l' (List.mem_cons_of_mem _ hl')), List.map_cons, List.sum_cons,
      nsmul_eq_mul]
    ring

/-- The irreducible integral of two particles: minus the area of the circle of radius one. -/
theorem irreducibleIntegral_one :
    (Mayer1940.rigidDisks 1).irreducibleIntegral volume 1 = -Real.pi := by
  have hvol : volume (region (bondGraph [((0 : Fin 2), (1 : Fin 2))])) =
      ENNReal.ofReal Real.pi := by
    have : region (bondGraph [((0 : Fin 2), (1 : Fin 2))]) = leaf Set.univ fun _ ↦ 0 := by
      ext y
      have h1 : y ∈ leaf (n := 0) Set.univ (fun _ ↦ 0) ↔ True ∧ Near 1 (y 0) 0 := Iff.rfl
      have h2 : y ∈ region (bondGraph [((0 : Fin 2), (1 : Fin 2))]) ↔ Near 1 0 (y 0) :=
        (bonds_iff [((0 : Fin 2), (1 : Fin 2))] (positions y)).symm.trans (by simp; rfl)
      rw [h1, h2, true_and]
      exact ⟨Near.symm, Near.symm⟩
    rw [this, volume_leaf MeasurableSet.univ measurable_const, volume_pi, Measure.pi_univ]
    simp
  rw [irreducibleIntegral_eq_single twoParticle_diagram (by decide), bondedVolume_eq,
    measureReal_def, hvol, ENNReal.toReal_ofReal Real.pi_pos.le]
  have := Real.pi_ne_zero
  simp [this]

/-- The irreducible integral of three particles. -/
theorem irreducibleIntegral_two :
    (Mayer1940.rigidDisks 1).irreducibleIntegral volume 2 = -Real.pi ^ 2 * A33 := by
  rw [irreducibleIntegral_eq_single threeParticle_diagram (by decide), A33]
  simp only [List.length_cons, List.length_nil]
  ring

/-- The irreducible integral of four particles. -/
theorem irreducibleIntegral_three :
    (Mayer1940.rigidDisks 1).irreducibleIntegral volume 3 =
      Real.pi ^ 3 * (3 * A44 - 6 * A45 + A46) := by
  rw [irreducibleIntegral_eq_diagrams fourParticle_diagrams (by decide), A44, A45, A46]
  simp only [fourParticleDiagrams, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil]
  push_cast
  ring

/-- The irreducible integral of five particles. -/
theorem irreducibleIntegral_four :
    (Mayer1940.rigidDisks 1).irreducibleIntegral volume 4 = -Real.pi ^ 4 * fiveParticleSum := by
  rw [irreducibleIntegral_eq_diagrams fiveParticle_diagrams (by decide +kernel), fiveParticleSum]
  have h5 : pentagon.length = 5 := rfl
  have h6 : threePaths.length = 6 := rfl
  simp only [fiveParticleDiagrams, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, h5, h6]
  push_cast
  ring

end Metropolis1953
