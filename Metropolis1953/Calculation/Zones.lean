module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Metropolis1953.EquationOfState.PeriodicSquare

/-! # Section III B: the zones around a particle

The area between the circles with the radii `d₀` and `K d₀` is divided into 64 zones of equal area
(p. 11). The number of the pairs of particles in the zones, extrapolated to the distance `d₀`, gives
the density `n` in the equation of state (10). -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory Filter Topology PeriodicSquare

/-- The area `ΔA² = (K² - 1) π d₀² / 64` of a zone. -/
noncomputable def zoneArea (d₀ K : ℝ) : ℝ := (K ^ 2 - 1) * Real.pi * d₀ ^ 2 / 64

/-- Equation (12): the distance `r` is in the zone `m`. -/
def InZone (d₀ K : ℝ) (m : ℕ) (r : ℝ) : Prop :=
  (m - 1) * zoneArea d₀ K + Real.pi * d₀ ^ 2 < Real.pi * r ^ 2 ∧
    Real.pi * r ^ 2 ≤ m * zoneArea d₀ K + Real.pi * d₀ ^ 2

private theorem zoneArea_pos {d₀ K : ℝ} (hd : 0 < d₀) (hK : 1 < K) : 0 < zoneArea d₀ K := by
  have : 0 < K ^ 2 - 1 := by nlinarith
  unfold zoneArea
  have := Real.pi_pos
  positivity

/-- **The sixty-four zones** (`eq:12`), p. 11: a distance `r` with `d₀ < r ≤ K d₀` is in exactly one
of the zones `1, …, 64`, and the others are in none of them. -/
theorem existsUnique_inZone {d₀ K : ℝ} (hd : 0 < d₀) (hK : 1 < K) {r : ℝ} (hr : 0 ≤ r) :
    (d₀ < r ∧ r ≤ K * d₀ ↔ ∃ m ∈ Icc 1 64, InZone d₀ K m r) ∧
      ∀ m m', InZone d₀ K m r → InZone d₀ K m' r → m = m' := by
  have hz := zoneArea_pos hd hK
  have hπ := Real.pi_pos
  have h64 : 64 * zoneArea d₀ K + Real.pi * d₀ ^ 2 = Real.pi * (K * d₀) ^ 2 := by
    unfold zoneArea
    ring
  refine ⟨⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩, ?_⟩
  · set t := (Real.pi * r ^ 2 - Real.pi * d₀ ^ 2) / zoneArea d₀ K with ht
    have htz : t * zoneArea d₀ K = Real.pi * r ^ 2 - Real.pi * d₀ ^ 2 := div_mul_cancel₀ _ hz.ne'
    have h3 : 0 < t := by
      have : d₀ ^ 2 < r ^ 2 := by gcongr
      refine div_pos (by nlinarith) hz
    have h4 : t ≤ 64 := by
      rw [ht, div_le_iff₀ hz, sub_le_iff_le_add, h64]
      gcongr
    refine ⟨⌈t⌉₊, mem_Icc.2 ⟨Nat.ceil_pos.2 h3, Nat.ceil_le.2 (by exact_mod_cast h4)⟩, ?_, ?_⟩
    · have := mul_lt_mul_of_pos_right (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one h3.le)) hz
      linarith
    · have := mul_le_mul_of_nonneg_right (Nat.le_ceil t) hz.le
      linarith
  · rintro ⟨m, hm, h1, h2⟩
    rw [mem_Icc] at hm
    have h3 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
    have h4 : (m : ℝ) ≤ 64 := by exact_mod_cast hm.2
    constructor
    · refine lt_of_pow_lt_pow_left₀ 2 hr (lt_of_mul_lt_mul_left ?_ hπ.le)
      nlinarith
    · refine le_of_sq_le_sq ?_ (by positivity)
      refine le_of_mul_le_mul_left ?_ hπ
      rw [← h64]
      nlinarith
  · have key : ∀ m m' : ℕ, InZone d₀ K m r → InZone d₀ K m' r → m ≤ m' := by
      intro m m' h h'
      have h1 := h.1.trans_le h'.2
      have h2 : ((m : ℝ) - 1) * zoneArea d₀ K < m' * zoneArea d₀ K := by linarith
      have h3 := lt_of_mul_lt_mul_right h2 hz.le
      have h4 : (m : ℝ) < m' + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast h4)
    exact fun m m' h h' ↦ le_antisymm (key m m' h h') (key m' m h' h)

/-- The area of a disc. -/
private theorem volume_disc {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume {y : Fin 2 → ℝ | √(∑ k, y k ^ 2) ≤ ρ} = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
  have hm : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ) :=
    Metric.isClosed_closedBall.measurableSet
  have h := (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hm.nullMeasurableSet
  rw [EuclideanSpace.volume_closedBall_fin_two] at h
  rw [mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hρ, ← h]
  congr 1
  ext x
  simp [EuclideanSpace.norm_eq]

/-- **The zones have equal areas** (`eq:12`), p. 11. -/
theorem volume_inZone {d₀ K : ℝ} (hd : 0 < d₀) (hK : 1 < K) {m : ℕ} (hm : 1 ≤ m) :
    volume.real {y : Fin 2 → ℝ | InZone d₀ K m √(∑ k, y k ^ 2)} = zoneArea d₀ K := by
  have hz := zoneArea_pos hd hK
  have hπ := Real.pi_pos
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hin : ∀ c : ℝ, 0 ≤ c → ∀ y : Fin 2 → ℝ, Real.pi * √(∑ k, y k ^ 2) ^ 2 ≤ c ↔
      √(∑ k, y k ^ 2) ≤ √(c / Real.pi) := by
    intro c hc y
    rw [Real.le_sqrt (Real.sqrt_nonneg _) (by positivity), le_div_iff₀' hπ]
  have hvol : ∀ c : ℝ, 0 ≤ c →
      volume {y : Fin 2 → ℝ | Real.pi * √(∑ k, y k ^ 2) ^ 2 ≤ c} = ENNReal.ofReal c := by
    intro c hc
    simp only [hin c hc]
    rw [volume_disc (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hπ.ne']
  have ha : 0 ≤ (m - 1) * zoneArea d₀ K + Real.pi * d₀ ^ 2 := by
    have := sub_nonneg.2 hm'
    positivity
  have hb : 0 ≤ m * zoneArea d₀ K + Real.pi * d₀ ^ 2 := by positivity
  have hset : {y : Fin 2 → ℝ | InZone d₀ K m √(∑ k, y k ^ 2)} =
      {y | Real.pi * √(∑ k, y k ^ 2) ^ 2 ≤ m * zoneArea d₀ K + Real.pi * d₀ ^ 2} \
        {y | Real.pi * √(∑ k, y k ^ 2) ^ 2 ≤ (m - 1) * zoneArea d₀ K + Real.pi * d₀ ^ 2} := by
    ext y
    simp only [InZone, Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
    exact and_comm
  have hcont : Continuous fun y : Fin 2 → ℝ ↦ Real.pi * √(∑ k, y k ^ 2) ^ 2 := by fun_prop
  have hsub : {y : Fin 2 → ℝ |
      Real.pi * √(∑ k, y k ^ 2) ^ 2 ≤ (m - 1) * zoneArea d₀ K + Real.pi * d₀ ^ 2} ⊆
        {y | Real.pi * √(∑ k, y k ^ 2) ^ 2 ≤ m * zoneArea d₀ K + Real.pi * d₀ ^ 2} := fun y hy ↦
    le_trans (Set.mem_ofPred_eq ▸ hy) (by nlinarith)
  rw [hset, measureReal_sdiff hsub
    (isClosed_le hcont continuous_const).measurableSet
      (by rw [hvol _ hb]; exact ENNReal.ofReal_ne_top),
    measureReal_def, measureReal_def, hvol _ ha, hvol _ hb, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb]
  ring

open scoped Classical in
/-- The number `N_m` of the pairs of particles at a distance in the zone `m`. -/
noncomputable def zonePairs {N : ℕ} {L : ℝ} (d₀ K : ℝ) (m : ℕ) (x : Configuration 2 N L) : ℕ :=
  #{p : Fin N × Fin N | p.1 < p.2 ∧ InZone d₀ K m (minDist (x p.1) (x p.2))}

/-- The outer radius of the zone `j`. -/
private noncomputable def zoneRadius (d₀ K j : ℝ) : ℝ :=
  √((j * zoneArea d₀ K + Real.pi * d₀ ^ 2) / Real.pi)

/-- The area of the disc within the zone `j`. -/
private theorem pi_mul_zoneRadius_sq {d₀ K j : ℝ} (hd : 0 < d₀) (hK : 1 < K) (hj : 0 ≤ j) :
    Real.pi * zoneRadius d₀ K j ^ 2 = j * zoneArea d₀ K + Real.pi * d₀ ^ 2 := by
  have hz := zoneArea_pos hd hK
  have hπ := Real.pi_pos
  rw [zoneRadius, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hπ.ne']

private theorem zoneRadius_nonneg (d₀ K j : ℝ) : 0 ≤ zoneRadius d₀ K j := Real.sqrt_nonneg _

private theorem zoneRadius_zero {d₀ : ℝ} (hd : 0 < d₀) (K : ℝ) : zoneRadius d₀ K 0 = d₀ := by
  have hπ := Real.pi_pos
  rw [zoneRadius, zero_mul, zero_add, mul_div_cancel_left₀ _ hπ.ne', Real.sqrt_sq hd.le]

/-- The zone `m` is the ring between the outer radii of the zones `m - 1` and `m`. -/
private theorem inZone_iff {d₀ K : ℝ} (hd : 0 < d₀) (hK : 1 < K) {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr : 0 ≤ r) : InZone d₀ K m r ↔ zoneRadius d₀ K (m - 1) < r ∧ r ≤ zoneRadius d₀ K m := by
  have hm' : (0 : ℝ) ≤ m - 1 := sub_nonneg.2 (by exact_mod_cast hm)
  rw [InZone, ← pi_mul_zoneRadius_sq hd hK hm', ← pi_mul_zoneRadius_sq hd hK (Nat.cast_nonneg m),
    mul_lt_mul_iff_right₀ Real.pi_pos, mul_le_mul_iff_right₀ Real.pi_pos,
    pow_lt_pow_iff_left₀ (zoneRadius_nonneg _ _ _) hr two_ne_zero,
    pow_le_pow_iff_left₀ hr (zoneRadius_nonneg _ _ _) two_ne_zero]

/-- For `K → 1` the outer radius of a zone tends to `d₀` from above. -/
private theorem tendsto_zoneRadius {d₀ j : ℝ} (hd : 0 < d₀) (hj : 0 < j) :
    Tendsto (fun K ↦ zoneRadius d₀ K j - d₀) (𝓝[>] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Continuous fun K ↦ zoneRadius d₀ K j - d₀ := by
      unfold zoneRadius zoneArea
      fun_prop
    have h1 : zoneRadius d₀ 1 j = d₀ := by
      rw [← zoneRadius_zero hd 1]
      simp [zoneRadius, zoneArea]
    simpa [h1] using (h.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with K hK
    refine sub_pos.2 (lt_of_pow_lt_pow_left₀ 2 (zoneRadius_nonneg _ _ _) ?_)
    refine lt_of_mul_lt_mul_left ?_ Real.pi_pos.le
    rw [pi_mul_zoneRadius_sq hd hK hj.le]
    exact lt_add_of_pos_left _ (mul_pos hj (zoneArea_pos hd hK))

/-- The volumes of the configurations with a given pair at a distance less than `c`, added over the
pairs. -/
private noncomputable def closerVolume (N : ℕ) (L : ℝ) [Fact (0 < L)] (d₀ c : ℝ) : ℝ :=
  ∑ p ∈ pairs N, volume.real {x : Configuration 2 N L |
    NoOverlap d₀ x ∧ minDist (x p.1) (x p.2) < c}

/-- The pairs in a zone are those closer than its outer radius without those closer than its inner
radius. -/
private theorem setIntegral_zonePairs {N : ℕ} {d₀ L : ℝ} [Fact (0 < L)] (hd : 0 < d₀) {K : ℝ}
    (hK : 1 < K) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in allowedRegion N d₀ L, (zonePairs d₀ K m (fun i k ↦ (x i k : AddCircle L)) : ℝ) =
      closerVolume N L d₀ (zoneRadius d₀ K m) - closerVolume N L d₀ (zoneRadius d₀ K (m - 1)) := by
  classical
  have hle : zoneRadius d₀ K (m - 1) ≤ zoneRadius d₀ K m := by
    have := zoneArea_pos hd hK
    have := Real.pi_pos
    unfold zoneRadius
    gcongr
    linarith
  have hc : ∀ p : Fin N × Fin N, Continuous fun x : Configuration 2 N L ↦
      minDist (x p.1) (x p.2) := fun p ↦ by fun_prop
  have hlt : ∀ p : Fin N × Fin N, ∀ c, MeasurableSet
      {x : Configuration 2 N L | NoOverlap d₀ x ∧ minDist (x p.1) (x p.2) < c} := fun p c ↦
    (measurableSet_noOverlap d₀).inter (isOpen_lt (hc p) continuous_const).measurableSet
  have hR : ∀ p : Fin N × Fin N, MeasurableSet
      {x : Configuration 2 N L | InZone d₀ K m (minDist (x p.1) (x p.2))} := by
    intro p
    have h : Continuous fun x : Configuration 2 N L ↦ Real.pi * minDist (x p.1) (x p.2) ^ 2 := by
      fun_prop
    exact (isOpen_lt continuous_const h).measurableSet.inter
      (isClosed_le h continuous_const).measurableSet
  have h1 := setIntegral_card_pairs d₀ (pairs N) hR
  have h2 : ∀ x : Configuration 2 N L, (zonePairs d₀ K m x : ℝ) =
      #{p ∈ pairs N | InZone d₀ K m (minDist (x p.1) (x p.2))} := by
    intro x
    rw [zonePairs, pairs, filter_filter]
  have h3 : ∫ x in allowedRegion N d₀ L, (zonePairs d₀ K m (fun i k ↦ (x i k : AddCircle L)) : ℝ) =
      ∑ p ∈ pairs N, volume.real {x : Configuration 2 N L |
        NoOverlap d₀ x ∧ InZone d₀ K m (minDist (x p.1) (x p.2))} := by
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ h2 (wrap L x))
  rw [h3, closerVolume, closerVolume, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  have hij := (mem_pairs.1 hp).ne
  have hsub : {x : Configuration 2 N L |
      NoOverlap d₀ x ∧ minDist (x p.1) (x p.2) < zoneRadius d₀ K (m - 1)} ⊆
        {x | NoOverlap d₀ x ∧ minDist (x p.1) (x p.2) < zoneRadius d₀ K m} := by
    rintro x ⟨h4, h5⟩
    exact ⟨h4, h5.trans_le hle⟩
  rw [← measureReal_sdiff hsub (hlt p _)]
  refine measureReal_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (volume_minDist_eq (L := L) hij (zoneRadius d₀ K m)), measure_eq_zero_iff_ae_notMem.1
      (volume_minDist_eq (L := L) hij (zoneRadius d₀ K (m - 1)))] with x hx hx'
  change (NoOverlap d₀ x ∧ InZone d₀ K m (minDist (x p.1) (x p.2))) ↔
    (NoOverlap d₀ x ∧ minDist (x p.1) (x p.2) < zoneRadius d₀ K m) ∧
      ¬(NoOverlap d₀ x ∧ minDist (x p.1) (x p.2) < zoneRadius d₀ K (m - 1))
  rw [inZone_iff hd hK hm (minDist_nonneg _ _)]
  constructor
  · rintro ⟨h, h4, h5⟩
    exact ⟨⟨h, lt_of_le_of_ne h5 hx⟩, fun h6 ↦ h6.2.not_gt h4⟩
  · rintro ⟨⟨h, h4⟩, h5⟩
    exact ⟨h, lt_of_le_of_ne (not_lt.1 fun h6 ↦ h5 ⟨h, h6⟩) (Ne.symm hx'), h4.le⟩

/-- The number of the pairs closer than the outer radius of the zone `j` by the density in the ring
around a particle, whose area is `j ΔA²`. -/
private theorem closerVolume_eq {N : ℕ} {d₀ L : ℝ} [Fact (0 < L)] (hN : 0 < N) (hd : 0 < d₀) {K : ℝ}
    (hK : 1 < K) (hZ : configurationIntegral N d₀ L ≠ 0) {j : ℝ} (hj : 0 ≤ j) :
    closerVolume N L d₀ (zoneRadius d₀ K j) / configurationIntegral N d₀ L /
        (N / 2 * zoneArea d₀ K) =
      j * densityNearContact N d₀ L (zoneRadius d₀ K j - d₀) := by
  have hz := zoneArea_pos hd hK
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rcases hj.eq_or_lt with rfl | hj'
  · have h : closerVolume N L d₀ (zoneRadius d₀ K 0) = 0 := by
      rw [zoneRadius_zero hd]
      refine sum_eq_zero fun p hp ↦ ?_
      rw [Set.eq_empty_of_forall_notMem (s := {x : Configuration 2 N L | _})
        fun x hx ↦ (hx.1 _ _ (mem_pairs.1 hp).ne).not_gt hx.2, measureReal_empty]
    simp [h]
  · rw [densityNearContact_eq, add_sub_cancel, pi_mul_zoneRadius_sq hd hK hj, add_sub_cancel_right,
      ← closerVolume]
    field_simp

/-- **The index `1/2`** (`IIIB:half`), p. 11: the middle of the zone `m` is at the distance `r` with
`π r² = (m - 1/2) ΔA² + π d₀²`. This is the distance `d₀` for the index `1/2`, so the extrapolation
of `N_m` to `r = d₀` is `N_{1/2}`. -/
theorem half_index {d₀ K r m : ℝ} (hd : 0 < d₀) (hK : 1 < K) (hr : 0 ≤ r)
    (h : Real.pi * r ^ 2 = (m - 1 / 2) * zoneArea d₀ K + Real.pi * d₀ ^ 2) :
    r = d₀ ↔ m = 1 / 2 := by
  have hz := zoneArea_pos hd hK
  constructor
  · rintro rfl
    have h0 : (m - 1 / 2) * zoneArea r K = 0 := by linarith
    linarith [(mul_eq_zero.1 h0).resolve_right hz.ne']
  · rintro rfl
    have h0 : r ^ 2 = d₀ ^ 2 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    exact (sq_eq_sq₀ hr hd.le).1 h0

/-- **The zones give the density** (`IIIB:contact`), p. 11: for a fixed zone `m`, as `K → 1`, the
canonical average of `N_m` divided by `N / 2` times the area of a zone tends to the density `n` at
the surface, the limit of `densityNearContact`. Both areas are those of full rings in the Euclidean
plane. The paper extrapolates the `N_m` of a fixed `K` to the surface. -/
theorem tendsto_zonePairs {N : ℕ} {d₀ L n : ℝ} (hN : 0 < N) (hd : 0 < d₀) (hL : 0 < L)
    (h : Tendsto (densityNearContact N d₀ L) (𝓝[>] 0) (𝓝 n)) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun K ↦ (∫ x in allowedRegion N d₀ L,
        (zonePairs d₀ K m (fun i k ↦ (x i k : AddCircle L)) : ℝ)) / configurationIntegral N d₀ L /
          (N / 2 * zoneArea d₀ K)) (𝓝[>] 1) (𝓝 n) := by
  have : Fact (0 < L) := ⟨hL⟩
  by_cases hZ : configurationIntegral N d₀ L = 0
  · have h0 : densityNearContact N d₀ L = fun _ ↦ 0 := by
      ext ε
      simp [densityNearContact, hZ]
    rw [h0] at h
    rw [tendsto_nhds_unique h tendsto_const_nhds]
    simp [hZ]
  · have hm' : (0 : ℝ) ≤ m - 1 := sub_nonneg.2 (by exact_mod_cast hm)
    have key : ∀ j : ℝ, 0 ≤ j → Tendsto
        (fun K ↦ j * densityNearContact N d₀ L (zoneRadius d₀ K j - d₀)) (𝓝[>] 1) (𝓝 (j * n)) := by
      intro j hj
      rcases hj.eq_or_lt with rfl | hj'
      · simp
      · exact (h.comp (tendsto_zoneRadius hd hj')).const_mul j
    have h1 := (key m (Nat.cast_nonneg m)).sub (key (m - 1) hm')
    rw [← sub_mul, sub_sub_cancel, one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    rw [setIntegral_zonePairs hd hK hm, sub_div, sub_div, closerVolume_eq hN hd hK hZ hm',
      closerVolume_eq hN hd hK hZ (Nat.cast_nonneg m)]

/-- **The factor between `N_{1/2}` and `n`** (`IIIB:contact`), pp. 11 and 17: if `N_{1/2}` is the
number of pairs that the density `n` at the surface gives for one zone, `N / 2 · n ΔA²`, then the
equation of state (10) gives `P A / N kT - 1 = π d₀² n / 2 = 64 N_{1/2} / (N (K² - 1))`. The factor
between `N_{1/2}` and `n` depends on `d₀` too; in this formula `d₀` cancels. -/
theorem contact_formula {N : ℕ} {d₀ K n Nhalf : ℝ} (hN : 0 < N) (hK : 1 < K)
    (h : Nhalf = N / 2 * n * zoneArea d₀ K) :
    Real.pi * d₀ ^ 2 * n / 2 = 64 * Nhalf / (N * (K ^ 2 - 1)) := by
  have hK' : K ^ 2 - 1 ≠ 0 := by nlinarith
  rw [h, zoneArea]
  field_simp

/-- **The example of Fig. 5** (`IIIB:contact`), pp. 17 and 22: `ν = 5`, `K = 1.5`, `N = 224`, and
`N_{1/2} = 6301`, which gives `P A / N kT - 1 = 64 N_{1/2} / (N² (K² - 1)) = 6.43`. The factor is
`N²` where `contact_formula` has `N`; it is right if `N_{1/2}` is a sum over the 224 configurations
of a cycle, while the paper says that the `N_m` were averaged. -/
theorem figure5 : |64 * 6301 / (224 ^ 2 * ((1.5 : ℝ) ^ 2 - 1)) - 6.43| < 0.005 := by
  rw [abs_lt]
  constructor <;> norm_num

/-- The value `N_{1/2} = 6301` of Fig. 5 is the mean of the three extrapolated values
(`IV:average`), p. 13. -/
theorem mean_of_runs : |((6367 : ℝ) + 6160 + 6377) / 3 - 6301| < 0.5 := by
  rw [abs_lt]
  constructor <;> norm_num

end Metropolis1953
