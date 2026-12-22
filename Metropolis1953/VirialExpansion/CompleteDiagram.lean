module

public import Metropolis1953.Basic.LensPairs
public import Metropolis1953.Basic.Relabelling
public import Metropolis1953.VirialExpansion.ClosedForms

/-! # Section V: the square with both diagonals

The integral `A₄,₆` in closed form, the ratio that the paper measured, and the exact third
coefficient of equation (14).

Four particles at distances less than one from each other have a pair at the longest distance, and
each of the six pairs is this pair on the same volume. When the longest pair is taken to `0` and `1`
by a similarity, the two other particles are a pair of points of the common part of the unit discs
around `0` and `1` at a distance less than one, `DiscIntersection.measureReal_lens_pairs`. -/

@[expose] public section

namespace Metropolis1953

open MeasureTheory DiscIntersection RelativePositions

/-- A numbering of four particles that begins with two given ones. -/
private theorem exists_perm {i j : Fin 4} (h : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  have hk : Equiv.swap 0 i 1 ≠ i := by
    intro h'
    have := (Equiv.swap (0 : Fin 4) i).injective (h'.trans (Equiv.swap_apply_left 0 i).symm)
    exact absurd this (by decide)
  refine ⟨(Equiv.swap 0 i).trans (Equiv.swap (Equiv.swap 0 i 1) j), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hk.symm h]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- The pairs of two of the four particles. -/
private def pairs : Finset (Fin 4 × Fin 4) := {p | p.1 < p.2}

/-- For each pair, a numbering of the particles that begins with it. -/
private theorem exists_numbering : ∃ σ : Fin 4 × Fin 4 → Equiv.Perm (Fin 4),
    ∀ p ∈ pairs, σ p 0 = p.1 ∧ σ p 1 = p.2 := by
  have h : ∀ p : Fin 4 × Fin 4, ∃ σ : Equiv.Perm (Fin 4), p ∈ pairs → σ 0 = p.1 ∧ σ 1 = p.2 := by
    intro p
    by_cases h : p.1 = p.2
    · exact ⟨1, fun hp ↦ absurd h (Finset.mem_filter.1 hp).2.ne⟩
    · obtain ⟨σ, hσ⟩ := exists_perm h
      exact ⟨σ, fun _ ↦ hσ⟩
  choose σ hσ using h
  exact ⟨σ, hσ⟩

/-- The four particles are at distances less than one from each other. -/
private def cluster : Set (Fin 3 → ℂ) := {y | ∀ i j, ‖positions y i - positions y j‖ < 1}

/-- The particles `0` and `1` are the pair at the longest distance, which is less than one. -/
private def longest : Set (Fin 3 → ℂ) :=
  {y | ‖y 0‖ < 1 ∧ ∀ i j, ‖positions y i - positions y j‖ ≤ ‖y 0‖}

/-- The particles `0` and `1` are the only pair at the longest distance, which is less than one. -/
private def longest' : Set (Fin 3 → ℂ) :=
  {y | ‖y 0‖ < 1 ∧ ∀ i j, i ≠ j → ¬(i = 0 ∧ j = 1) → ¬(i = 1 ∧ j = 0) →
    ‖positions y i - positions y j‖ < ‖y 0‖}

private theorem norm_relabel_zero {σ : Equiv.Perm (Fin 4)} {i j : Fin 4} (h0 : σ 0 = i)
    (h1 : σ 1 = j) (y : Fin 3 → ℂ) : ‖relabel σ y 0‖ = ‖positions y i - positions y j‖ := by
  rw [← h0, ← h1, norm_sub_rev]
  rfl

private theorem positions_relabel_sub (σ : Equiv.Perm (Fin 4)) (y : Fin 3 → ℂ) (i j : Fin 4) :
    positions (relabel σ y) i - positions (relabel σ y) j =
      positions y (σ i) - positions y (σ j) := by
  rw [positions_relabel, positions_relabel, sub_sub_sub_cancel_right]

private theorem volume_cluster_le : volume cluster ≤ 6 * volume longest := by
  obtain ⟨σ, hσ⟩ := exists_numbering
  have hsub : cluster ⊆ ⋃ p ∈ pairs, relabel (σ p) ⁻¹' longest := by
    intro y hy
    obtain ⟨p, hp, hmax⟩ := pairs.exists_max_image
      (fun p ↦ ‖positions y p.1 - positions y p.2‖) ⟨(0, 1), by decide⟩
    refine Set.mem_iUnion₂.2 ⟨p, hp, ?_⟩
    obtain ⟨h0, h1⟩ := hσ p hp
    change ‖relabel (σ p) y 0‖ < 1 ∧ ∀ i j, ‖positions (relabel (σ p) y) i -
      positions (relabel (σ p) y) j‖ ≤ ‖relabel (σ p) y 0‖
    rw [norm_relabel_zero h0 h1]
    refine ⟨hy _ _, fun i j ↦ ?_⟩
    rw [positions_relabel_sub]
    rcases lt_trichotomy (σ p i) (σ p j) with h | h | h
    · exact hmax (σ p i, σ p j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · rw [h, sub_self, norm_zero]
      exact norm_nonneg _
    · rw [norm_sub_rev]
      exact hmax (σ p j, σ p i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans_eq ?_)
  simp only [volume_preimage_relabel, Finset.sum_const, nsmul_eq_mul]
  rfl

private theorem le_volume_cluster (hm : MeasurableSet longest') :
    6 * volume longest' ≤ volume cluster := by
  obtain ⟨σ, hσ⟩ := exists_numbering
  have hlt : ∀ p ∈ pairs, ∀ y ∈ relabel (σ p) ⁻¹' longest',
      ‖positions y p.1 - positions y p.2‖ < 1 ∧
        ∀ i j, i ≠ j → ¬(i = p.1 ∧ j = p.2) → ¬(i = p.2 ∧ j = p.1) →
          ‖positions y i - positions y j‖ < ‖positions y p.1 - positions y p.2‖ := by
    intro p hp y hy
    obtain ⟨h0, h1⟩ := hσ p hp
    rw [← norm_relabel_zero h0 h1]
    refine ⟨hy.1, fun i j hij h h' ↦ ?_⟩
    have := hy.2 ((σ p).symm i) ((σ p).symm j) (by simpa using hij)
      (by rwa [Equiv.symm_apply_eq, Equiv.symm_apply_eq, h0, h1])
      (by rwa [Equiv.symm_apply_eq, Equiv.symm_apply_eq, h0, h1])
    rwa [positions_relabel_sub, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  have hsub : ⋃ p ∈ pairs, relabel (σ p) ⁻¹' longest' ⊆ cluster := by
    refine Set.iUnion₂_subset fun p hp y hy i j ↦ ?_
    obtain ⟨h1, h2⟩ := hlt p hp y hy
    by_cases hij : i = j
    · simp [hij]
    by_cases h : i = p.1 ∧ j = p.2
    · rwa [h.1, h.2]
    by_cases h' : i = p.2 ∧ j = p.1
    · rwa [h'.1, h'.2, norm_sub_rev]
    · exact (h2 i j hij h h').trans h1
  have hdisj : (pairs : Set (Fin 4 × Fin 4)).PairwiseDisjoint
      fun p ↦ relabel (σ p) ⁻¹' longest' := by
    intro p hp q hq hpq
    refine Set.disjoint_left.2 fun y hy hy' ↦ ?_
    have hp' := (Finset.mem_filter.1 hp).2
    have hq' := (Finset.mem_filter.1 hq).2
    have h1 := (hlt p hp y hy).2 q.1 q.2 hq'.ne (fun h ↦ hpq (Prod.ext h.1.symm h.2.symm))
      (fun h ↦ absurd (h.1 ▸ h.2 ▸ hq') hp'.not_gt)
    have h2 := (hlt q hq y hy').2 p.1 p.2 hp'.ne (fun h ↦ hpq (Prod.ext h.1 h.2))
      (fun h ↦ absurd (h.1 ▸ h.2 ▸ hp') hq'.not_gt)
    exact lt_asymm h1 h2
  have hmeas : ∀ p ∈ pairs, MeasurableSet (relabel (σ p) ⁻¹' longest') := fun p _ ↦
    (LinearMap.continuous_of_finiteDimensional (relabel (σ p))).measurable hm
  refine Eq.trans_le ?_ (measure_mono hsub)
  rw [measure_biUnion_finset hdisj hmeas]
  simp only [volume_preimage_relabel, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The coordinates of three points as one point and a pair of points. -/
private theorem measurePreserving_split : MeasurePreserving
    (fun y : Fin 3 → ℂ ↦ ((y 0, y 1, y 2) : ℂ × ℂ × ℂ)) volume volume := by
  have h := (MeasurePreserving.id (volume : Measure ℂ)).prod (volume_preserving_finTwoArrow ℂ)
  exact h.comp (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℂ) 0)

private theorem positions_three (y : Fin 3 → ℂ) : positions y = ![0, y 0, y 1, y 2] := by
  ext i
  fin_cases i <;> rfl

/-- The pairs of points of the common part of the discs around `0` and `1` at a distance less than
one. -/
private def lensPairs : Set (ℂ × ℂ) :=
  {p | p.1 ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1 ∧
    p.2 ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1 ∧ dist p.2 p.1 < 1}

/-- The same pairs with the boundaries: the closed discs, and distances of at most one. -/
private def closedLensPairs : Set (ℂ × ℂ) :=
  {p | p.1 ∈ Metric.closedBall (0 : ℂ) 1 ∩ Metric.closedBall 1 1 ∧
    p.2 ∈ Metric.closedBall (0 : ℂ) 1 ∩ Metric.closedBall 1 1 ∧ dist p.2 p.1 ≤ 1}

private theorem measurableSet_lensPairs : MeasurableSet lensPairs := by
  have h : MeasurableSet (Metric.ball (0 : ℂ) 1 ∩ Metric.ball 1 1) :=
    measurableSet_ball.inter measurableSet_ball
  exact (measurable_fst h).inter ((measurable_snd h).inter
    (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const))

private theorem measurableSet_closedLensPairs : MeasurableSet closedLensPairs := by
  have h : MeasurableSet (Metric.closedBall (0 : ℂ) 1 ∩ Metric.closedBall 1 1) :=
    measurableSet_closedBall.inter measurableSet_closedBall
  exact (measurable_fst h).inter ((measurable_snd h).inter
    (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const))

private theorem dist_inv_mul (x z w : ℂ) :
    dist (x⁻¹ * z) (x⁻¹ * w) = ‖z - w‖ / ‖x‖ := by
  rw [dist_eq_norm, ← mul_sub, norm_mul, norm_inv, inv_mul_eq_div]

private theorem inv_smul_mem_lensPairs {x : ℂ} (hx : x ≠ 0) (u w : ℂ) :
    x⁻¹ • (u, w) ∈ lensPairs ↔ (‖u‖ < ‖x‖ ∧ ‖u - x‖ < ‖x‖) ∧ (‖w‖ < ‖x‖ ∧ ‖w - x‖ < ‖x‖) ∧
      ‖w - u‖ < ‖x‖ := by
  have h0 : (0 : ℂ) = x⁻¹ * 0 := by simp
  have h1 : (1 : ℂ) = x⁻¹ * x := by simp [hx]
  change (dist (x⁻¹ * u) 0 < 1 ∧ dist (x⁻¹ * u) 1 < 1) ∧
    (dist (x⁻¹ * w) 0 < 1 ∧ dist (x⁻¹ * w) 1 < 1) ∧ dist (x⁻¹ * w) (x⁻¹ * u) < 1 ↔ _
  rw [h0, h1]
  simp only [dist_inv_mul, div_lt_one (norm_pos_iff.2 hx), sub_zero]

private theorem inv_smul_mem_closedLensPairs {x : ℂ} (hx : x ≠ 0) (u w : ℂ) :
    x⁻¹ • (u, w) ∈ closedLensPairs ↔ (‖u‖ ≤ ‖x‖ ∧ ‖u - x‖ ≤ ‖x‖) ∧ (‖w‖ ≤ ‖x‖ ∧ ‖w - x‖ ≤ ‖x‖) ∧
      ‖w - u‖ ≤ ‖x‖ := by
  have h0 : (0 : ℂ) = x⁻¹ * 0 := by simp
  have h1 : (1 : ℂ) = x⁻¹ * x := by simp [hx]
  change (dist (x⁻¹ * u) 0 ≤ 1 ∧ dist (x⁻¹ * u) 1 ≤ 1) ∧
    (dist (x⁻¹ * w) 0 ≤ 1 ∧ dist (x⁻¹ * w) 1 ≤ 1) ∧ dist (x⁻¹ * w) (x⁻¹ * u) ≤ 1 ↔ _
  rw [h0, h1]
  simp only [dist_inv_mul, div_le_one (norm_pos_iff.2 hx), sub_zero]

private theorem volume_longest_le :
    volume longest ≤ ENNReal.ofReal (Real.pi / 3) * volume lensPairs := by
  have h : volume closedLensPairs = volume lensPairs := volume_closed_lens_pairs
  rw [← h, ← volume_similar measurableSet_closedLensPairs]
  refine (measure_mono fun y hy ↦ ?_).trans (measurePreserving_split.measure_preimage_le _)
  refine ⟨hy.1, ?_⟩
  obtain ⟨-, h⟩ := hy
  rw [positions_three] at h
  have a₁ := h 2 0
  have a₂ := h 2 1
  have a₃ := h 3 0
  have a₄ := h 3 1
  have a₅ := h 3 2
  simp only [Matrix.cons_val, sub_zero] at a₁ a₂ a₃ a₄ a₅
  by_cases hx : y 0 = 0
  · simp [closedLensPairs, hx]
  · exact (inv_smul_mem_closedLensPairs hx _ _).2 ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩, a₅⟩

private theorem longest'_eq : longest' = (fun y : Fin 3 → ℂ ↦ ((y 0, y 1, y 2) : ℂ × ℂ × ℂ)) ⁻¹'
    {q | ‖q.1‖ < 1 ∧ q.1⁻¹ • q.2 ∈ lensPairs} := by
  ext y
  change (‖y 0‖ < 1 ∧ ∀ i j, i ≠ j → ¬(i = 0 ∧ j = 1) → ¬(i = 1 ∧ j = 0) →
    ‖positions y i - positions y j‖ < ‖y 0‖) ↔ ‖y 0‖ < 1 ∧ (y 0)⁻¹ • (y 1, y 2) ∈ lensPairs
  refine and_congr_right fun _ ↦ ?_
  rw [positions_three]
  constructor
  · intro h
    have a₁ := h 2 0 (by decide) (by decide) (by decide)
    have a₂ := h 2 1 (by decide) (by decide) (by decide)
    have a₃ := h 3 0 (by decide) (by decide) (by decide)
    have a₄ := h 3 1 (by decide) (by decide) (by decide)
    have a₅ := h 3 2 (by decide) (by decide) (by decide)
    simp only [Matrix.cons_val, sub_zero] at a₁ a₂ a₃ a₄ a₅
    exact (inv_smul_mem_lensPairs (norm_pos_iff.1 ((norm_nonneg _).trans_lt a₁)) _ _).2
      ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩, a₅⟩
  · intro h
    have hx : y 0 ≠ 0 := by
      intro h0
      simp [lensPairs, h0] at h
    obtain ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩, a₅⟩ := (inv_smul_mem_lensPairs hx _ _).1 h
    have b₁ := a₁
    have b₂ := a₂
    have b₃ := a₃
    have b₄ := a₄
    have b₅ := a₅
    rw [← norm_neg] at b₁ b₃
    rw [norm_sub_rev] at b₂ b₄ b₅
    intro i j
    fin_cases i <;> fin_cases j <;> simp [*]

private theorem measurableSet_similar :
    MeasurableSet {q : ℂ × ℂ × ℂ | ‖q.1‖ < 1 ∧ q.1⁻¹ • q.2 ∈ lensPairs} := by
  have h : Measurable fun q : ℂ × ℂ × ℂ ↦ q.1⁻¹ • q.2 := by fun_prop
  exact (measurableSet_lt measurable_fst.norm (measurable_const (a := (1 : ℝ)))).inter
    (h measurableSet_lensPairs)

/-- **The four particles at distances less than one**: each of the six pairs is the longest one on
the same volume, and the similarity that takes the longest pair to `0` and `1` takes the two other
particles to a pair of points of the lens. -/
private theorem volume_cluster : volume.real cluster = Real.pi ^ 2 *
    (Real.pi - 3 * √3 / 2 + 1 / Real.pi) := by
  have hm : MeasurableSet longest' := by
    rw [longest'_eq]
    exact measurePreserving_split.measurable measurableSet_similar
  have h : volume longest' = ENNReal.ofReal (Real.pi / 3) * volume lensPairs := by
    rw [longest'_eq, measurePreserving_split.measure_preimage
      measurableSet_similar.nullMeasurableSet, volume_similar measurableSet_lensPairs]
  have h' : volume cluster = 6 * (ENNReal.ofReal (Real.pi / 3) * volume lensPairs) :=
    le_antisymm (volume_cluster_le.trans (by gcongr; exact volume_longest_le))
      (h ▸ le_volume_cluster hm)
  have hJ : volume.real lensPairs = _ := measureReal_lens_pairs
  rw [measureReal_def] at hJ ⊢
  rw [h', ENNReal.toReal_mul, ENNReal.toReal_mul, hJ, ENNReal.toReal_ofReal (by positivity)]
  have hpi := Real.pi_ne_zero
  simp only [ENNReal.toReal_ofNat]
  field_simp
  ring

/-- **The square with both diagonals** (`V:ratio`), p. 14. The paper measured this integral by Monte
Carlo integration. The value is known (Rowlinson 1964, Hemmer 1965, quoted by Clisby and McCoy,
arXiv cond-mat/0303098, Table 2); the derivation, by the longest of the six distances and the area
common to three discs, is this formalization's own. -/
theorem A46_eq : A46 = 1 - 3 * √3 / (2 * Real.pi) + 1 / Real.pi ^ 2 := by
  have h : {z : Fin 3 → ℂ |
      ∀ b ∈ ([(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)] : List (Fin 4 × Fin 4)),
      ‖(Fin.cons 0 z : Fin 4 → ℂ) b.1 - (Fin.cons 0 z : Fin 4 → ℂ) b.2‖ < 1} = cluster := by
    ext z
    change (∀ b ∈ ([(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)] : List (Fin 4 × Fin 4)),
      ‖positions z b.1 - positions z b.2‖ < 1) ↔ ∀ i j, ‖positions z i - positions z j‖ < 1
    constructor
    · intro h i j
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at h
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
      have g₁ := h₁
      have g₂ := h₂
      have g₃ := h₃
      have g₄ := h₄
      have g₅ := h₅
      have g₆ := h₆
      rw [norm_sub_rev] at g₁ g₂ g₃ g₄ g₅ g₆
      fin_cases i <;> fin_cases j <;> first | assumption | simp
    · exact fun h b _ ↦ h b.1 b.2
  have hpi := Real.pi_ne_zero
  rw [A46, bondedVolume_eq_complex, h, volume_cluster]
  field_simp

private theorem pi_bounds : (3.1415926 < Real.pi ∧ Real.pi < 3.1415927) ∧
    1.7320508 < √3 ∧ √3 < 1.7320509 :=
  ⟨⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩,
    Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- **The measured ratio** (`V:ratio`), p. 15: `A₄,₆ / A₄,₅` is `0.752` up to the error `0.002` that
the paper gives. The paper prints the ratio as `A₄,₆ / A₄,₄`, which is less than `0.6`. -/
theorem measured_ratio : |A46 / A45 - 0.752| < 0.002 ∧ A46 / A44 < 0.6 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := pi_bounds
  have hpi := Real.pi_pos
  have h44 : Real.pi ^ 2 * A44 = Real.pi ^ 2 - 16 / 3 := by
    rw [A44_eq]
    field_simp
  have h45 : Real.pi ^ 2 * A45 = Real.pi ^ 2 - √3 * Real.pi - 5 / 6 := by
    rw [A45_eq]
    field_simp
  have h46 : Real.pi ^ 2 * A46 = Real.pi ^ 2 - 3 / 2 * (√3 * Real.pi) + 1 := by
    rw [A46_eq]
    field_simp
  have hl : 1.7320508 * 3.1415926 < √3 * Real.pi := by gcongr
  have hu : √3 * Real.pi < 1.7320509 * 3.1415927 := by gcongr
  have hl' : 3.1415926 ^ 2 < Real.pi ^ 2 := by gcongr
  have hu' : Real.pi ^ 2 < 3.1415927 ^ 2 := by gcongr
  norm_num at hl hu hl' hu'
  have hp : Real.pi ^ 2 ≠ 0 := by positivity
  rw [← mul_div_mul_left A46 A45 hp, ← mul_div_mul_left A46 A44 hp, h44, h45, h46]
  have h0 : 0 < Real.pi ^ 2 - √3 * Real.pi - 5 / 6 := by linarith
  have h0' : 0 < Real.pi ^ 2 - 16 / 3 := by linarith
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ h0, div_lt_iff₀ h0, div_lt_iff₀ h0']
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- The third coefficient of equation (13) in closed form (`eq:14`). -/
theorem C₃_eq :
    C₃ = 2 * √3 * Real.pi ^ 3 / 9 - 3 * Real.pi ^ 2 / 2 + 10 * √3 * Real.pi / 9 := by
  have h3 : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * √3 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpi := Real.pi_ne_zero
  have h : Real.pi ^ 3 * (6 * A45 - 3 * A44 - A46) =
      2 * Real.pi ^ 3 - 9 / 2 * √3 * Real.pi ^ 2 + 10 * Real.pi := by
    rw [A44_eq, A45_eq, A46_eq]
    field_simp
    ring
  rw [C₃, h3, h, div_eq_iff (by positivity)]
  linear_combination -(2 / 3 * Real.pi ^ 3 + 10 / 3 * Real.pi) * hs

/-- **Equation (14), the third coefficient with the exact integral** (`eq:14`), p. 15: the value of
`C₃` differs from the printed `3.179`, which comes from the measured ratio, by less than `0.004`. -/
theorem equation14_C₃_exact : |C₃ - 3.179| < 0.004 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := pi_bounds
  have hpi := Real.pi_pos
  have hl : 1.7320508 * 3.1415926 < √3 * Real.pi := by gcongr
  have hu : √3 * Real.pi < 1.7320509 * 3.1415927 := by gcongr
  have hl' : 3.1415926 ^ 2 < Real.pi ^ 2 := by gcongr
  have hu' : Real.pi ^ 2 < 3.1415927 ^ 2 := by gcongr
  have hl'' : 1.7320508 * 3.1415926 ^ 3 < √3 * Real.pi ^ 3 := by gcongr
  have hu'' : √3 * Real.pi ^ 3 < 1.7320509 * 3.1415927 ^ 3 := by gcongr
  norm_num at hl hu hl' hu' hl'' hu''
  rw [C₃_eq, abs_lt]
  constructor <;> linarith

end Metropolis1953
