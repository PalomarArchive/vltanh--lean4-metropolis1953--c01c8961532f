module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure
public import Metropolis1953.Basic.RandomMaps
public import Metropolis1953.Method.Moves

/-! # Section II: a lower bound for the law of the configurations

After a number of sweeps the law of the configuration has a lower bound that does not depend on the
configuration at first: Doeblin's condition. The method is compared with a simpler process, in which
the particles land in succession at independent uniform points of balls. The centres of the balls of
a particle are waypoints on a shortest path from its first position to the origin, at small
distances, so that the moves are shorter than the maximum displacement. A move is allowed with a
probability of at least `c` when the differences between the new position of the particle and those
of the others are in a set `G`. This holds for a potential, with the differences for which it is at
most a constant, and for small rigid spheres, with the distances of at least a diameter. If the
complement of `G` has a small volume, then all moves of the process are allowed with a probability
of at least one half, also when the points of the last sweep are given. -/

@[expose] public section

namespace RandomMaps

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- Independent random variables keep their law when one of them is replaced by an independent one
with the same law. -/
theorem measurePreserving_update {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) :
    MeasurePreserving (fun p : (∀ i, α i) × α i ↦ Function.update p.1 i p.2)
      ((Measure.infinitePi μ).prod (μ i)) (Measure.infinitePi μ) := by
  have hm : Measurable fun p : (∀ i, α i) × α i ↦ Function.update p.1 i p.2 := by
    refine .of_eval fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simpa using measurable_snd
    · simp only [Function.update_of_ne hj]
      fun_prop
  refine ⟨hm, Measure.eq_infinitePi μ fun s t ht ↦ ?_⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet fun j _ ↦ ht j)]
  by_cases hi : i ∈ s
  · have h : (fun p : (∀ i, α i) × α i ↦ Function.update p.1 i p.2) ⁻¹' (s : Set ι).pi t =
        ((s.erase i : Finset ι) : Set ι).pi t ×ˢ t i := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, SetLike.mem_coe, Finset.mem_erase]
      constructor
      · refine fun h ↦ ⟨fun j hj ↦ ?_, by simpa using h i hi⟩
        simpa [hj.1] using h j hj.2
      · rintro ⟨h₁, h₂⟩ j hj
        rcases eq_or_ne j i with rfl | hj'
        · simpa using h₂
        · simpa [hj'] using h₁ j ⟨hj', hj⟩
    rw [h, Measure.prod_prod, Measure.infinitePi_pi _ fun j _ ↦ ht j, Finset.prod_erase_mul _ _ hi]
  · have h : (fun p : (∀ i, α i) × α i ↦ Function.update p.1 i p.2) ⁻¹' (s : Set ι).pi t =
        (s : Set ι).pi t ×ˢ Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, SetLike.mem_coe, Set.mem_univ,
        and_true]
      refine forall₂_congr fun j hj ↦ ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rw [h, Measure.prod_prod, Measure.infinitePi_pi _ fun j _ ↦ ht j, measure_univ, mul_one]

/-- If an event `E` does not depend on the variable `i`, and an event `T` has a probability of at
most `η` in this variable, whatever the others are, then the probability of both events is at most
`η` times the probability of `E`. -/
theorem measure_inter_le_mul {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) {E T : Set (∀ i, α i)} (hE : MeasurableSet E) (hT : MeasurableSet T) {η : ℝ≥0∞}
    (hEi : ∀ v t, Function.update v i t ∈ E ↔ v ∈ E)
    (hTi : ∀ v, μ i {t | Function.update v i t ∈ T} ≤ η) :
    Measure.infinitePi μ (E ∩ T) ≤ η * Measure.infinitePi μ E := by
  have h := measurePreserving_update μ i
  rw [← h.measure_preimage (hE.inter hT).nullMeasurableSet,
    Measure.prod_apply (h.measurable (hE.inter hT)), ← setLIntegral_const,
    ← lintegral_indicator hE]
  refine lintegral_mono fun v ↦ ?_
  have hsub : Prod.mk v ⁻¹' ((fun p : (∀ i, α i) × α i ↦ Function.update p.1 i p.2) ⁻¹' (E ∩ T)) =
      {t | v ∈ E ∧ Function.update v i t ∈ T} := by
    ext t; simp [hEi]
  rw [hsub]
  by_cases hv : v ∈ E
  · simpa only [hv, true_and, Set.indicator_of_mem] using hTi v
  · simp [hv]

variable {X U V : Type*} {f : ℕ → X → U → X} {g : ℕ → X → V → X}

/-- The first `n` steps use the first `n` random numbers only. -/
private lemma trajectory_congr (x : X) {u v : ℕ → U} {n : ℕ} (h : ∀ m < n, u m = v m) :
    trajectory f x u n = trajectory f x v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [trajectory]
    rw [ih fun m hm ↦ h m (hm.trans n.lt_succ_self), h n n.lt_succ_self]

variable [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace V]
  {ν : Measure U} [IsProbabilityMeasure ν] {ρ : Measure V} [IsProbabilityMeasure ρ]

private lemma measurable_trajectory_right (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) (x : X)
    (n : ℕ) : Measurable fun u : ℕ → U ↦ trajectory f x u n :=
  (measurable_trajectory hf n).comp measurable_prodMk_left

/-- The law of the point after the step `n`, in terms of its law before the step. -/
theorem measure_trajectory_succ (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) (x : X) (n : ℕ)
    {B : Set X} (hB : MeasurableSet B) :
    Measure.infinitePi (fun _ : ℕ ↦ ν) {u | trajectory f x u (n + 1) ∈ B} =
      ∫⁻ z, ν {v | f n z v ∈ B}
        ∂(Measure.infinitePi fun _ : ℕ ↦ ν).map fun u ↦ trajectory f x u n := by
  have h := measurePreserving_update (fun _ : ℕ ↦ ν) n
  have hB' : MeasurableSet {u : ℕ → U | trajectory f x u (n + 1) ∈ B} :=
    measurable_trajectory_right hf x (n + 1) hB
  have hT : Measurable fun z ↦ ν {v | f n z v ∈ B} := measurable_measure_prodMk_left (hf n hB)
  rw [lintegral_map hT (measurable_trajectory_right hf x n),
    ← h.measure_preimage hB'.nullMeasurableSet, Measure.prod_apply (h.measurable hB')]
  refine lintegral_congr fun u ↦ congrArg ν (Set.ext fun v ↦ ?_)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, trajectory, Function.update_self]
  rw [trajectory_congr x fun m hm ↦ Function.update_of_ne hm.ne _ _]

/-- **Comparison of two iterations of random maps.** If each step of the maps `f` has at least `κ`
times the law of the step of the maps `g`, restricted to the steps in `S`, then `n` steps of the
maps `f` have at least `κⁿ` times the law of `n` steps of the maps `g`, restricted to the
trajectories with all their steps in `S`. The bound for the steps is needed at the points of a set
`A` that the maps `f` preserve. -/
theorem pow_mul_le_measure_trajectory (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2)
    (hg : ∀ n, Measurable fun z : X × V ↦ g n z.1 z.2) {S : ℕ → Set (X × V)}
    (hS : ∀ n, MeasurableSet (S n)) {A : Set X} (hA : MeasurableSet A)
    (hinv : ∀ n, ∀ x ∈ A, ∀ u, f n x u ∈ A) {κ : ℝ≥0∞}
    (h : ∀ n, ∀ y ∈ A, ∀ B, MeasurableSet B →
      κ * ρ {v | (y, v) ∈ S n ∧ g n y v ∈ B} ≤ ν {u | f n y u ∈ B})
    {x : X} (hx : x ∈ A) (n : ℕ) {B : Set X} (hB : MeasurableSet B) :
    κ ^ n * Measure.infinitePi (fun _ : ℕ ↦ ρ)
        {v | (∀ m < n, (trajectory g x v m, v m) ∈ S m) ∧ trajectory g x v n ∈ B} ≤
      Measure.infinitePi (fun _ : ℕ ↦ ν) {u | trajectory f x u n ∈ B} := by
  have hgm (n : ℕ) : Measurable fun v : ℕ → V ↦ trajectory g x v n :=
    measurable_trajectory_right hg x n
  have hQ (n : ℕ) : MeasurableSet {v : ℕ → V | ∀ m < n, (trajectory g x v m, v m) ∈ S m} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun m ↦ .iInter fun _ ↦ (hgm m).prodMk (measurable_pi_apply m) (hS m)
  induction n generalizing B with
  | zero =>
    simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, true_and, trajectory, pow_zero,
      one_mul]
    by_cases hxB : x ∈ B <;> simp [hxB]
  | succ n ih =>
    set Q := {v : ℕ → V | ∀ m < n, (trajectory g x v m, v m) ∈ S m} with hQdef
    set μ := ((Measure.infinitePi fun _ : ℕ ↦ ρ).restrict Q).map fun v ↦ trajectory g x v n
    -- The bound after `n` steps.
    have hle : κ ^ n • μ ≤ (Measure.infinitePi fun _ : ℕ ↦ ν).map fun u ↦ trajectory f x u n := by
      refine Measure.le_iff.2 fun C hC ↦ ?_
      rw [smul_apply, Measure.map_apply (hgm n) hC, Measure.restrict_apply (hgm n hC),
        Measure.map_apply (measurable_trajectory_right hf x n) hC, Set.inter_comm]
      exact ih hC
    have hμA : ∀ᵐ y ∂κ ^ n • μ, y ∈ A := by
      refine ae_mono hle ?_
      exact (ae_map_iff (measurable_trajectory_right hf x n).aemeasurable hA).2
        (.of_forall fun u ↦ trajectory_mem hinv hx u n)
    have hT : MeasurableSet {z : X × V | z ∈ S n ∧ g n z.1 z.2 ∈ B} := (hS n).inter (hg n hB)
    have hTm : Measurable fun y ↦ ρ {v | (y, v) ∈ S n ∧ g n y v ∈ B} :=
      measurable_measure_prodMk_left hT
    rw [measure_trajectory_succ hf x n hB]
    refine le_trans ?_ (lintegral_mono' hle le_rfl)
    refine le_trans (le_of_eq ?_) (lintegral_mono_ae (hμA.mono fun y hy ↦ h n y hy B hB))
    rw [lintegral_const_mul _ hTm, lintegral_smul_measure, lintegral_map hTm (hgm n), smul_eq_mul,
      ← mul_assoc, ← pow_succ', ← lintegral_indicator (hQ n)]
    congr 1
    have hup := measurePreserving_update (fun _ : ℕ ↦ ρ) n
    have hE : MeasurableSet {v : ℕ → V | (∀ m < n + 1, (trajectory g x v m, v m) ∈ S m) ∧
        trajectory g x v (n + 1) ∈ B} := (hQ (n + 1)).inter (hgm (n + 1) hB)
    rw [← hup.measure_preimage hE.nullMeasurableSet, Measure.prod_apply (hup.measurable hE)]
    refine lintegral_congr fun v ↦ ?_
    have hv (m : ℕ) (hm : m ≤ n) (t : V) :
        trajectory g x (Function.update v n t) m = trajectory g x v m :=
      trajectory_congr x fun l hl ↦ Function.update_of_ne (hl.trans_le hm).ne _ _
    have hset (t : V) : t ∈ Prod.mk v ⁻¹' ((fun p : (ℕ → V) × V ↦ Function.update p.1 n p.2) ⁻¹'
        {v | (∀ m < n + 1, (trajectory g x v m, v m) ∈ S m) ∧ trajectory g x v (n + 1) ∈ B}) ↔
        v ∈ Q ∧ (trajectory g x v n, t) ∈ S n ∧ g n (trajectory g x v n) t ∈ B := by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, trajectory, Function.update_self,
        hv n le_rfl, Nat.forall_lt_succ_right, hQdef, and_assoc]
      refine and_congr_left fun _ ↦ forall₂_congr fun m hm ↦ ?_
      rw [hv m hm.le, Function.update_of_ne hm.ne]
    by_cases hvQ : v ∈ Q
    · rw [Set.indicator_of_mem hvQ]
      refine congrArg ρ (Set.ext fun t ↦ ?_)
      rw [hset t, and_iff_right hvQ]
      rfl
    · rw [Set.indicator_of_notMem hvQ]
      refine (measure_mono_null (fun t ht ↦ hvQ ((hset t).1 ht).1) measure_empty)

end RandomMaps

namespace Metropolis1953

open MeasureTheory ProbabilityTheory Filter RandomMaps
open scoped ENNReal

variable {D N : ℕ} {L : ℝ}

/-- From each point to each other point there is a sequence of waypoints on a shortest path, at
small distances, whose length does not depend on the points. -/
private lemma exists_waypoints (hL : 0 < L) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ x c : Fin D → AddCircle L, ∃ w : ℕ → Fin D → AddCircle L,
      w 0 = x ∧ w K = c ∧ ∀ m, ‖w (m + 1) - w m‖ ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (L / ε)
  have hK0 : (0 : ℝ) < K := (div_pos hL hε).trans hK
  refine ⟨K, fun x c ↦ ?_⟩
  have hs (k : Fin D) : ∃ s : ℝ, (s : AddCircle L) = c k - x k ∧ |s| ≤ L := by
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (c k - x k)
    refine ⟨s - round (L⁻¹ * s) * L, ?_, ?_⟩
    · rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
        sub_zero]
      exact hs
    · rw [← AddCircle.norm_eq]
      refine (AddCircle.norm_le_half_period L hL.ne').trans ?_
      rw [abs_of_pos hL]; linarith
  choose s hs hsL using hs
  refine ⟨fun m k ↦ x k + ((m / K : ℝ) * s k : ℝ), ?_, ?_, fun m ↦ ?_⟩
  · funext k; simp
  · funext k
    simp only [div_self hK0.ne', one_mul, hs, add_sub_cancel]
  · refine (pi_norm_le_iff_of_nonneg hε.le).2 fun k ↦ ?_
    simp only [Pi.sub_apply, add_sub_add_left_eq_sub, ← AddCircle.coe_sub]
    have h : ((m + 1 : ℕ) / K : ℝ) * s k - m / K * s k = s k / K := by push_cast; ring
    rw [h]
    calc _ ≤ |s k / K| := QuotientAddGroup.norm_mk_le_norm
      _ ≤ L / K := by rw [abs_div, abs_of_pos hK0]; gcongr; exact hsL k
      _ ≤ ε := by rw [div_le_iff₀ hK0]; rw [div_lt_iff₀ hε] at hK; linarith

/-- The number of moves that the particle `j` has made after `n` moves. -/
private def moved (N : ℕ) (j : Fin N) (n : ℕ) : ℕ := (n + (N - 1 - j)) / N

private lemma moved_zero (j : Fin N) : moved N j 0 = 0 := by
  have := j.2
  exact Nat.div_eq_of_lt (by omega)

private lemma moved_succ [NeZero N] (j : Fin N) (n : ℕ) :
    moved N j (n + 1) = moved N j n + if j = Fin.ofNat N n then 1 else 0 := by
  have hj := j.2
  have h : n + 1 + (N - 1 - j) = n + (N - 1 - j) + 1 := by omega
  rw [moved, moved, h, Nat.succ_div]
  congr 1
  refine if_congr ?_ rfl rfl
  rw [Fin.ext_iff, Fin.val_ofNat]
  have h' : n + (N - 1 - j) + 1 = n + (N - j) := by omega
  rw [h']
  constructor
  · intro h
    have h₁ : n + (N - j) + j ≡ 0 + j [MOD N] := (Nat.modEq_zero_iff_dvd.2 h).add_right _
    rw [show n + (N - (j : ℕ)) + j = n + N by omega, zero_add] at h₁
    have h₂ : n % N = j % N := by simpa [Nat.ModEq] using h₁
    rw [h₂, Nat.mod_eq_of_lt hj]
  · intro h
    have h₁ : n + (N - j) ≡ j + (N - j) [MOD N] :=
      Nat.ModEq.add_right _ (by rw [Nat.ModEq, Nat.mod_eq_of_lt hj, ← h])
    rw [show (j : ℕ) + (N - j) = N by omega] at h₁
    exact Nat.modEq_zero_iff_dvd.1 (h₁.trans (by simp [Nat.ModEq]))

/-- The random number of the game of chance is less than `c` with probability `c`, whatever the
displacement is. -/
private lemma moveNumbers_inter {c : ℝ} (hc1 : c ≤ 1) (S : Set (Fin D → ℝ)) :
    moveNumbers D {u | u.2 < c ∧ u.1 ∈ S} = ENNReal.ofReal c * moveNumbers D {u | u.1 ∈ S} := by
  have h₂ : IsProbabilityMeasure (volume[|Set.Ioo (0 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  have h₃ : (volume[|Set.Ioo (0 : ℝ) 1]) (Set.Iio c) = ENNReal.ofReal c := by
    rw [cond_apply measurableSet_Ioo, Set.Ioo_inter_Iio, min_eq_right hc1]
    simp
  have e₁ : {u : (Fin D → ℝ) × ℝ | u.2 < c ∧ u.1 ∈ S} = S ×ˢ Set.Iio c := by
    ext u; simp [and_comm]
  have e₂ : {u : (Fin D → ℝ) × ℝ | u.1 ∈ S} = S ×ˢ Set.univ := by
    ext u; simp
  rw [e₁, e₂, moveNumbers, Measure.prod_prod, Measure.prod_prod, h₃, measure_univ, mul_one,
    mul_comm]

variable [Fact (0 < L)]

/-- **The density of the displacement.** The displaced particle lands in a set `T` of points at a
distance less than `α` from its position `a`, in each coordinate, with a probability of at least the
volume of `T` divided by `(2 α)ᴰ`. This holds also if the displacement goes around the circle. -/
private lemma volume_le_moveNumbers {α : ℝ} (hα : 0 < α) (a : Fin D → AddCircle L)
    {T : Set (Fin D → AddCircle L)} (hT : MeasurableSet T) (hTa : ∀ y ∈ T, ∀ k, ‖y k - a k‖ < α) :
    (ENNReal.ofReal (2 * α) ^ D)⁻¹ * volume T ≤
      moveNumbers D {u | (fun k ↦ a k + (α * u.1 k : ℝ)) ∈ T} := by
  obtain ⟨X, rfl⟩ : ∃ X : Fin D → ℝ, (fun k ↦ (X k : AddCircle L)) = a :=
    ⟨fun k ↦ (QuotientAddGroup.mk_surjective (a k)).choose,
      funext fun k ↦ (QuotientAddGroup.mk_surjective (a k)).choose_spec⟩
  have hL : 0 < L := Fact.out
  have hmk : Measurable fun s : Fin D → ℝ ↦ fun k ↦ (s k : AddCircle L) :=
    .of_eval fun k ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply k)
  set S : Set (Fin D → ℝ) := (fun s k ↦ (s k : AddCircle L)) ⁻¹' T with hSdef
  have hS : MeasurableSet S := hmk hT
  have hvol : volume T =
      volume (S ∩ Set.univ.pi fun k ↦ Set.Ioc (X k - L / 2) (X k - L / 2 + L)) := by
    have h := measurePreserving_pi
      (fun k ↦ volume.restrict (Set.Ioc (X k - L / 2) (X k - L / 2 + L))) (fun _ ↦ volume)
      (fun k ↦ AddCircle.measurePreserving_mk L (X k - L / 2))
    rw [← Measure.restrict_pi_pi, ← volume_pi, ← volume_pi] at h
    rw [← h.measure_preimage hT.nullMeasurableSet, Measure.restrict_apply hS]
  have hsub : S ∩ (Set.univ.pi fun k ↦ Set.Ioc (X k - L / 2) (X k - L / 2 + L)) ⊆
      (Set.univ.pi fun k ↦ Set.Ioo (X k - α) (X k + α)) ∩ S := by
    rintro s ⟨hs, hs'⟩
    refine ⟨fun k _ ↦ ?_, hs⟩
    have h₁ := hTa _ hs k
    have h₂ := hs' k (Set.mem_univ k)
    have h₃ : |s k - X k| ≤ |L| / 2 := by
      rw [abs_of_pos hL, abs_le]
      constructor <;> linarith [h₂.1, h₂.2]
    rw [← AddCircle.coe_sub, (AddCircle.norm_coe_eq_abs_iff L hL.ne').2 h₃, abs_lt] at h₁
    constructor <;> linarith [h₁.1, h₁.2]
  have hmeas : Measurable fun (u : (Fin D → ℝ) × ℝ) k ↦ X k + α * u.1 k := by fun_prop
  have h3 := congrArg (fun μ ↦ μ S) (equation3 (D := D) hα X)
  rw [Measure.map_apply hmeas hS, cond_apply (.univ_pi fun _ ↦ measurableSet_Ioo)] at h3
  have hP : volume (Set.univ.pi fun k ↦ Set.Ioo (X k - α) (X k + α)) =
      ENNReal.ofReal (2 * α) ^ D := by
    rw [volume_pi_pi]
    simp only [Real.volume_Ioo, add_sub_sub_cancel, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hP] at h3
  calc _ ≤ (ENNReal.ofReal (2 * α) ^ D)⁻¹ *
        volume ((Set.univ.pi fun k ↦ Set.Ioo (X k - α) (X k + α)) ∩ S) := by
        rw [hvol]; gcongr
    _ = _ := by
        rw [← h3]
        congr 1

/-- The displacement of a particle has at least the uniform law on the points at a distance less
than `α`, times a constant. The move is made when the random number of the game of chance is less
than `c` and the differences between the new position and those of the other particles are in
`G`. -/
private lemma volume_le_step {α c : ℝ} (hα : 0 < α) (hc1 : c ≤ 1) {G : Set (Fin D → AddCircle L)}
    (hG : MeasurableSet G) {i : Fin N} {x : Configuration D N L}
    {g : (Fin D → ℝ) × ℝ → Configuration D N L}
    (hacc : ∀ u, u.2 < c → (∀ j, j ≠ i → displaced α i x u.1 i - x j ∈ G) →
      g u = displaced α i x u.1)
    {B : Set (Configuration D N L)} (hB : MeasurableSet B) :
    ENNReal.ofReal c * (ENNReal.ofReal (2 * α) ^ D)⁻¹ *
        volume {y | (‖y - x i‖ < α ∧ ∀ j, j ≠ i → y - x j ∈ G) ∧ Function.update x i y ∈ B} ≤
      moveNumbers D {u | g u ∈ B} := by
  set T := {y | (‖y - x i‖ < α ∧ ∀ j, j ≠ i → y - x j ∈ G) ∧ Function.update x i y ∈ B} with hTdef
  have hT : MeasurableSet T := by
    have h₁ : MeasurableSet {y : Fin D → AddCircle L | ‖y - x i‖ < α} :=
      measurableSet_lt (by fun_prop) measurable_const
    have h₂ : MeasurableSet {y : Fin D → AddCircle L | ∀ j, j ≠ i → y - x j ∈ G} := by
      simp only [Set.ofPred_forall]
      exact .iInter fun j ↦ .iInter fun _ ↦ (measurable_id.sub_const (x j)) hG
    exact (h₁.inter h₂).inter (measurable_update x hB)
  have h := volume_le_moveNumbers hα (x i) hT fun y hy k ↦
    (norm_le_pi_norm (y - x i) k).trans_lt hy.1.1
  rw [mul_assoc]
  refine (mul_le_mul_right h _).trans ?_
  refine (moveNumbers_inter hc1 {ξ : Fin D → ℝ | (fun k ↦ x i k + (α * ξ k : ℝ)) ∈ T}).ge.trans
    (measure_mono ?_)
  rintro u ⟨huc, hu, huB⟩
  have h : g u = displaced α i x u.1 := by
    refine hacc u huc fun j hj ↦ ?_
    simpa only [displaced, Function.update_self] using hu.2 j hj
  change g u ∈ B
  rw [h]
  exact huB

/-- The uniform law on the points at a distance of at most `r` from the origin. -/
private noncomputable def ballLaw (D : ℕ) (L r : ℝ) [Fact (0 < L)] :
    Measure (Fin D → AddCircle L) := volume[|Metric.closedBall 0 r]

private lemma volume_ball_ne_zero {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall (0 : Fin D → AddCircle L) r) ≠ 0 :=
  (Metric.measure_closedBall_pos volume _ hr).ne'

private lemma isProbabilityMeasure_ballLaw {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (ballLaw D L r) :=
  cond_isProbabilityMeasure (volume_ball_ne_zero hr)

private lemma ballLaw_le (r : ℝ) (T : Set (Fin D → AddCircle L)) :
    ballLaw D L r T ≤ (volume (Metric.closedBall (0 : Fin D → AddCircle L) r))⁻¹ * volume T := by
  rw [ballLaw, cond_apply measurableSet_closedBall]
  gcongr
  exact Set.inter_subset_right

/-- The particle whose turn it is goes to the point at `v` from its next waypoint. -/
private def place (w : Fin N → ℕ → Fin D → AddCircle L) [NeZero N] (n : ℕ)
    (x : Configuration D N L) (v : Fin D → AddCircle L) : Configuration D N L :=
  Function.update x (Fin.ofNat N n) (w (Fin.ofNat N n) (moved N (Fin.ofNat N n) n + 1) + v)

section Place

variable [NeZero N] {w : Fin N → ℕ → Fin D → AddCircle L} {x : Configuration D N L}

omit [Fact (0 < L)] in
private lemma measurable_place (n : ℕ) :
    Measurable fun z : Configuration D N L × (Fin D → AddCircle L) ↦ place w n z.1 z.2 := by
  refine .of_eval fun j ↦ ?_
  rcases eq_or_ne j (Fin.ofNat N n) with rfl | hj
  · simp only [place, Function.update_self]
    fun_prop
  · simp only [place, Function.update_of_ne hj]
    fun_prop

omit [Fact (0 < L)] in
/-- The positions of the particles after `n` moves. -/
private lemma trajectory_place (hw : ∀ j, w j 0 = x j) (v : ℕ → Fin D → AddCircle L) (n : ℕ)
    (j : Fin N) :
    trajectory (place w) x v n j =
      w j (moved N j n) + if moved N j n = 0 then 0 else v ((moved N j n - 1) * N + j) := by
  induction n with
  | zero => simp [moved_zero, trajectory, hw]
  | succ n ih =>
    rw [trajectory, place]
    rcases eq_or_ne j (Fin.ofNat N n) with rfl | hj
    · have h : moved N (Fin.ofNat N n) n * N + (Fin.ofNat N n : Fin N) = n := by
        have hN := NeZero.pos N
        have h₁ : n + (N - 1 - n % N) = (N - 1) + n / N * N := by
          have h₂ := Nat.mod_add_div n N
          have h₃ := Nat.mod_lt n hN
          rw [mul_comm] at h₂
          omega
        rw [moved, Fin.val_ofNat, h₁, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega),
          zero_add, mul_comm, Nat.div_add_mod]
      rw [Function.update_self, moved_succ, ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero _),
        Nat.add_sub_cancel, h]
    · rw [Function.update_of_ne hj, ih, moved_succ, ite_eq_right hj, add_zero]

omit [Fact (0 < L)] in
/-- When all paths have reached the origin, the position of a particle is its last random
point. -/
private lemma trajectory_place_late (hw : ∀ j, w j 0 = x j) {K : ℕ} (hK : ∀ j, ∀ m ≥ K, w j m = 0)
    (v : ℕ → Fin D → AddCircle L) {r : ℕ} (hr : r ≤ N) (j : Fin N) :
    trajectory (place w) x v ((K + 1) * N + r) j =
      if (j : ℕ) < r then v ((K + 1) * N + j) else v (K * N + j) := by
  have hj := j.2
  have h : moved N j ((K + 1) * N + r) = K + 1 + if (j : ℕ) < r then 1 else 0 := by
    have h₁ : (K + 1) * N + r + (N - 1 - j) = r + (N - 1 - j) + (K + 1) * N := by ring
    rw [moved, h₁, Nat.add_mul_div_right _ _ (NeZero.pos N), add_comm]
    congr 1
    split_ifs with hjr
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
  rw [trajectory_place hw, h, hK j _ (by omega), zero_add, ite_eq_right (by omega)]
  split_ifs <;> rfl

end Place

section Sweeps

variable [NeZero N] {w : Fin N → ℕ → Fin D → AddCircle L} {x : Configuration D N L} {α : ℝ}
  {G : Set (Fin D → AddCircle L)} {K : ℕ}

/-- The configurations and random numbers for which the move `n` is shorter than `α` and gives
differences in `G`. -/
private def steps (α : ℝ) (G : Set (Fin D → AddCircle L)) (w : Fin N → ℕ → Fin D → AddCircle L)
    (n : ℕ) : Set (Configuration D N L × (Fin D → AddCircle L)) :=
  {z | ‖place w n z.1 z.2 (Fin.ofNat N n) - z.1 (Fin.ofNat N n)‖ < α ∧
    ∀ j, j ≠ Fin.ofNat N n → place w n z.1 z.2 (Fin.ofNat N n) - z.1 j ∈ G}

omit [Fact (0 < L)] in
private lemma measurableSet_steps (hG : MeasurableSet G) (n : ℕ) :
    MeasurableSet (steps α G w n) := by
  have hp : Measurable fun z : Configuration D N L × (Fin D → AddCircle L) ↦
      place w n z.1 z.2 (Fin.ofNat N n) := (measurable_pi_apply _).comp (measurable_place n)
  have hd (j : Fin N) : Measurable fun z : Configuration D N L × (Fin D → AddCircle L) ↦
      place w n z.1 z.2 (Fin.ofNat N n) - z.1 j := by fun_prop
  have h₁ : MeasurableSet {z : Configuration D N L × (Fin D → AddCircle L) |
      ‖place w n z.1 z.2 (Fin.ofNat N n) - z.1 (Fin.ofNat N n)‖ < α} :=
    measurableSet_lt (hd _).norm measurable_const
  have h₂ : MeasurableSet {z : Configuration D N L × (Fin D → AddCircle L) |
      ∀ j, j ≠ Fin.ofNat N n → place w n z.1 z.2 (Fin.ofNat N n) - z.1 j ∈ G} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun j ↦ .iInter fun _ ↦ hd j hG
  exact h₁.inter h₂

/-- The points in which the particles land in the last of `K + 2` sweeps. -/
private def last (N K : ℕ) (v : ℕ → Fin D → AddCircle L) : Configuration D N L :=
  fun j ↦ v ((K + 1) * N + j)

/-- The configurations in which the differences of the positions of the particles are in `G`. -/
private def good (N : ℕ) (G : Set (Fin D → AddCircle L)) : Set (Configuration D N L) :=
  {y | ∀ i j, j < i → y i - y j ∈ G}

omit [Fact (0 < L)] [NeZero N] in
private lemma measurable_last : Measurable (last (D := D) (L := L) N K) :=
  .of_eval fun _ ↦ measurable_pi_apply _

omit [Fact (0 < L)] [NeZero N] in
private lemma measurableSet_good (hG : MeasurableSet G) : MeasurableSet (good N G) := by
  simp only [good, Set.ofPred_forall]
  exact .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦
    (show Measurable fun y : Configuration D N L ↦ y i - y j by fun_prop) hG

omit [Fact (0 < L)] [NeZero N] in
private lemma last_update {m : ℕ} (hm : m < (K + 1) * N) (v : ℕ → Fin D → AddCircle L)
    (t : Fin D → AddCircle L) : last N K (Function.update v m t) = last N K v :=
  funext fun _ ↦ Function.update_of_ne (by omega) _ _

/-- A difference with a uniform point of a ball is outside `G` with a probability of at most `η`. -/
private lemma ballLaw_sub_le {r : ℝ} {η : ℝ≥0∞}
    (hη : (volume (Metric.closedBall (0 : Fin D → AddCircle L) r))⁻¹ * volume Gᶜ ≤ η)
    (hG : MeasurableSet G) (p q : Fin D → AddCircle L) :
    ballLaw D L r {t | p + t - q ∉ G} ≤ η ∧ ballLaw D L r {t | p - t ∉ G} ≤ η := by
  constructor <;> refine (ballLaw_le r _).trans (le_trans (le_of_eq ?_) hη) <;> congr 1
  · have h := (measurePreserving_add_right (volume : Measure (Fin D → AddCircle L))
      (p - q)).measure_preimage hG.compl.nullMeasurableSet
    rw [← h]
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff]
    rw [show p + t - q = t + (p - q) by abel]
  · exact (Measure.measurePreserving_sub_left (volume : Measure (Fin D → AddCircle L))
      p).measure_preimage hG.compl.nullMeasurableSet

/-- **Few sweeps are bad.** Whatever the last positions of the particles are, the preceding random
numbers give differences in `G` in all moves with a probability of at least one half, if the
complement of `G` has a small volume. -/
private lemma half_le (hα : 0 < α) (hG : MeasurableSet G) {η : ℝ≥0∞}
    (hη : (volume (Metric.closedBall (0 : Fin D → AddCircle L) (α / 4)))⁻¹ * volume Gᶜ ≤ η)
    (hηK : (((K + 2) * N : ℕ) : ℝ≥0∞) * (N * η) ≤ 2⁻¹) (hw₀ : ∀ j, w j 0 = x j)
    (hw : ∀ j m, ‖w j (m + 1) - w j m‖ ≤ α / 4) (hK : ∀ j, ∀ m ≥ K, w j m = 0)
    {B : Set (Configuration D N L)} (hB : MeasurableSet B) :
    2⁻¹ * Measure.infinitePi (fun _ : ℕ ↦ ballLaw D L (α / 4)) {v | last N K v ∈ good N G ∩ B} ≤
      Measure.infinitePi (fun _ : ℕ ↦ ballLaw D L (α / 4))
        {v | (∀ m < (K + 2) * N, (trajectory (place w) x v m, v m) ∈ steps α G w m) ∧
          trajectory (place w) x v ((K + 2) * N) ∈ B} := by
  have hα4 : 0 < α / 4 := by positivity
  have hρ := isProbabilityMeasure_ballLaw (D := D) (L := L) hα4
  set P := Measure.infinitePi fun _ : ℕ ↦ ballLaw D L (α / 4)
  set E := {v : ℕ → Fin D → AddCircle L | last N K v ∈ good N G ∩ B} with hEdef
  have hE : MeasurableSet E := measurable_last ((measurableSet_good hG).inter hB)
  have hN := NeZero.pos N
  -- The move `m` gives a difference outside `G` to the particle `j`.
  set T : ℕ → Fin N → Set (ℕ → Fin D → AddCircle L) := fun m j ↦
    {v | j ≠ Fin.ofNat N m ∧
      w (Fin.ofNat N m) (moved N (Fin.ofNat N m) m + 1) + v m - trajectory (place w) x v m j ∉ G}
    with hTdef
  have hT (m : ℕ) (j : Fin N) : MeasurableSet (T m j) := by
    have h₁ : Measurable fun v : ℕ → Fin D → AddCircle L ↦ trajectory (place w) x v m :=
      (measurable_trajectory (fun n ↦ measurable_place n) m).comp measurable_prodMk_left
    have h₂ : Measurable fun v : ℕ → Fin D → AddCircle L ↦ w (Fin.ofNat N m)
        (moved N (Fin.ofNat N m) m + 1) + v m - trajectory (place w) x v m j := by fun_prop
    exact (MeasurableSet.const (j ≠ Fin.ofNat N m)).inter (h₂ hG.compl)
  have hbad (m : ℕ) (hm : m < (K + 2) * N) (j : Fin N) : P (E ∩ T m j) ≤ η * P E := by
    rcases lt_or_ge m ((K + 1) * N) with hmK | hmK
    · -- Before the last sweep the point of the move `m` itself is replaced.
      refine measure_inter_le_mul _ m hE (hT m j)
        (fun v t ↦ by simp only [hEdef, Set.mem_ofPred_eq, last_update hmK]) fun v ↦ ?_
      refine (measure_mono fun t ht ↦ ?_).trans (ballLaw_sub_le hη hG
        (w (Fin.ofNat N m) (moved N (Fin.ofNat N m) m + 1)) (trajectory (place w) x v m j)).1
      have h := ht.2
      rwa [Function.update_self,
        trajectory_congr x fun l hl ↦ Function.update_of_ne hl.ne _ _] at h
    · -- In the last sweep the difference is good, or the point of the particle `j` is replaced.
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmK
      have hr : r < N := by
        have : (K + 2) * N = (K + 1) * N + N := by ring
        omega
      have hi : Fin.ofNat N ((K + 1) * N + r) = ⟨r, hr⟩ := by
        ext; simp [Nat.mod_eq_of_lt hr]
      have hpos (v : ℕ → Fin D → AddCircle L) : v ∈ T ((K + 1) * N + r) j ↔ (j : ℕ) ≠ r ∧
          v ((K + 1) * N + r) -
            (if (j : ℕ) < r then v ((K + 1) * N + j) else v (K * N + j)) ∉ G := by
        have hmv : K ≤ moved N ⟨r, hr⟩ ((K + 1) * N + r) + 1 := by
          refine Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hN).2 ?_)
          have : (K + 1) * N = K * N + N := by ring
          omega
        simp only [hTdef, Set.mem_ofPred_eq, hi, trajectory_place_late hw₀ hK v hr.le j,
          hK _ _ hmv, zero_add, Ne, Fin.ext_iff]
      rcases lt_or_ge (j : ℕ) r with hjr | hjr
      · have h : E ∩ T ((K + 1) * N + r) j = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.2 fun v hv ↦ ?_
          have h := ((hpos v).1 hv.2).2
          rw [ite_eq_left hjr] at h
          exact h (hv.1.1 ⟨r, hr⟩ j hjr)
        rw [h, measure_empty]
        exact zero_le
      · have hj := j.2
        have hKN : (K + 1) * N = K * N + N := by ring
        refine measure_inter_le_mul _ (K * N + j) hE (hT _ j)
          (fun v t ↦ by simp only [hEdef, Set.mem_ofPred_eq, last_update (show K * N + j <
            (K + 1) * N by omega)]) fun v ↦ ?_
        refine (measure_mono fun t ht ↦ ?_).trans
          (ballLaw_sub_le hη hG (v ((K + 1) * N + r)) 0).2
        have h := ((hpos _).1 ht).2
        rwa [ite_eq_right hjr.not_gt, Function.update_self, Function.update_of_ne (by omega)] at h
  -- Every random number is a point of the ball.
  have hball : ∀ᵐ v ∂P, ∀ n, ‖v n‖ ≤ α / 4 := by
    refine ae_all_iff.2 fun n ↦ ?_
    have h : ∀ᵐ t ∂ballLaw D L (α / 4), ‖t‖ ≤ α / 4 := by
      filter_upwards [ae_cond_mem (μ := volume) measurableSet_closedBall] with t ht
      exact mem_closedBall_zero_iff.1 ht
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ballLaw D L (α / 4))
      n).quasiMeasurePreserving.ae h
  set F := {v : ℕ → Fin D → AddCircle L |
    (∀ m < (K + 2) * N, (trajectory (place w) x v m, v m) ∈ steps α G w m) ∧
      trajectory (place w) x v ((K + 2) * N) ∈ B}
  have hcover : P E ≤ P (F ∪ ⋃ m ∈ Finset.range ((K + 2) * N), ⋃ j, E ∩ T m j) := by
    refine measure_mono_ae ?_
    filter_upwards [hball] with v hv hvE
    by_cases hvT : ∃ m < (K + 2) * N, ∃ j, v ∈ T m j
    · obtain ⟨m, hm, j, hj⟩ := hvT
      exact .inr (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hm))
        (Set.mem_iUnion.2 ⟨j, hvE, hj⟩))
    · push Not at hvT
      refine .inl ⟨fun m hm ↦ ⟨?_, fun j hj ↦ ?_⟩, ?_⟩
      · simp only [place, Function.update_self]
        set i := Fin.ofNat N m
        have h₁ : ‖trajectory (place w) x v m i - w i (moved N i m)‖ ≤ α / 4 := by
          rw [trajectory_place hw₀, add_sub_cancel_left]
          split_ifs
          · simpa using hα4.le
          · exact hv _
        rw [norm_sub_rev] at h₁
        calc _ = ‖(w i (moved N i m + 1) - w i (moved N i m)) + v m +
              (w i (moved N i m) - trajectory (place w) x v m i)‖ := by congr 1; abel
          _ ≤ α / 4 + α / 4 + α / 4 :=
            norm_add₃_le.trans (add_le_add (add_le_add (hw i _) (hv m)) h₁)
          _ < α := by linarith
      · simp only [place, Function.update_self]
        by_contra h
        exact hvT m hm j ⟨hj, h⟩
      · have h : trajectory (place w) x v ((K + 2) * N) = last N K v := by
          funext j
          rw [show (K + 2) * N = (K + 1) * N + N by ring, trajectory_place_late hw₀ hK v le_rfl,
            ite_eq_left j.2]
          rfl
        rw [h]
        exact hvE.2
  have hsum : P (⋃ m ∈ Finset.range ((K + 2) * N), ⋃ j, E ∩ T m j) ≤ 2⁻¹ * P E := by
    calc _ ≤ ∑ m ∈ Finset.range ((K + 2) * N), ∑ j, P (E ∩ T m j) :=
          (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun m _ ↦ measure_iUnion_fintype_le _ _)
      _ ≤ ∑ m ∈ Finset.range ((K + 2) * N), ∑ _j : Fin N, η * P E :=
          Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun j _ ↦
            hbad m (Finset.mem_range.1 hm) j
      _ = (((K + 2) * N : ℕ) : ℝ≥0∞) * (N * η) * P E := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
      _ ≤ _ := mul_le_mul_left hηK _
  have h := (hcover.trans (measure_union_le _ _)).trans (add_le_add le_rfl hsum)
  have h₂ : P E = 2⁻¹ * P E + 2⁻¹ * P E := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  nth_rw 1 [h₂] at h
  exact ENNReal.le_of_add_le_add_right (by finiteness) h

end Sweeps

/-- **Doeblin's condition for the method.** Let `G` be a set of differences of positions whose
complement has a small volume. The maps `f n` displace the particles in succession, at least when
the number `ξ₃` of the game of chance is less than `c` and the differences between the new position
of the particle and those of the others are in `G`. Then the law of the configuration after `m`
sweeps is at least a nonzero measure `φ` that does not depend on the configuration at first. -/
theorem exists_minorization (D N : ℕ) (L : ℝ) [Fact (0 < L)] [NeZero N] {α : ℝ} (hα : 0 < α) :
    ∃ ε > 0, ∀ G : Set (Fin D → AddCircle L), MeasurableSet G → volume Gᶜ ≤ ε → ∀ c > 0, c ≤ 1 →
      ∃ m > 0, ∃ φ : Measure (Configuration D N L), φ ≠ 0 ∧
        ∀ (A : Set (Configuration D N L))
          (f : ℕ → Configuration D N L → (Fin D → ℝ) × ℝ → Configuration D N L), MeasurableSet A →
          (∀ n, Measurable fun z : _ × _ ↦ f n z.1 z.2) → (∀ n, ∀ x ∈ A, ∀ u, f n x u ∈ A) →
          (∀ n, ∀ x ∈ A, ∀ u, u.2 < c →
            (∀ j, j ≠ Fin.ofNat N n →
              displaced α (Fin.ofNat N n) x u.1 (Fin.ofNat N n) - x j ∈ G) →
            f n x u = displaced α (Fin.ofNat N n) x u.1) →
          ∀ x ∈ A, ∀ B, MeasurableSet B →
            φ B ≤ Measure.infinitePi (fun _ : ℕ ↦ moveNumbers D)
              {u | trajectory f x u (m * N) ∈ B} := by
  have hα4 : 0 < α / 4 := by positivity
  obtain ⟨K, hK⟩ := exists_waypoints (Fact.out : 0 < L) D hα4
  have hρ := isProbabilityMeasure_ballLaw (D := D) (L := L) hα4
  have hN : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne N
  set b := volume (Metric.closedBall (0 : Fin D → AddCircle L) (α / 4)) with hb
  have hb₀ : b ≠ 0 := volume_ball_ne_zero hα4
  have hb₁ : b ≠ ⊤ := measure_ne_top _ _
  set M : ℝ≥0∞ := (((K + 2) * N : ℕ) : ℝ≥0∞) * N with hM
  have hM₀ : M ≠ 0 := mul_ne_zero (by exact_mod_cast (Nat.mul_pos (by omega) (NeZero.pos N)).ne') hN
  have hM₁ : M ≠ ⊤ := by finiteness
  set η : ℝ≥0∞ := 2⁻¹ * M⁻¹ with hη
  have hη₀ : η ≠ 0 := by simp [hη, hM₁]
  have hηK : (((K + 2) * N : ℕ) : ℝ≥0∞) * (N * η) ≤ 2⁻¹ := by
    rw [← mul_assoc, ← hM, hη, mul_left_comm, ENNReal.mul_inv_cancel hM₀ hM₁, mul_one]
  refine ⟨b * η, pos_iff_ne_zero.2 (mul_ne_zero hb₀ hη₀), fun G hG hGε c hc hc1 ↦
    ⟨K + 2, by omega, ?_⟩⟩
  have hGη : b⁻¹ * volume Gᶜ ≤ η := by
    calc _ ≤ b⁻¹ * (b * η) := by gcongr
      _ = η := by rw [← mul_assoc, ENNReal.inv_mul_cancel hb₀ hb₁, one_mul]
  set κ := ENNReal.ofReal c * (ENNReal.ofReal (2 * α) ^ D)⁻¹ * b with hκdef
  have hκ : κ ≠ 0 := mul_ne_zero (mul_ne_zero (by simpa using hc)
    (ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))) hb₀
  set P := Measure.infinitePi fun _ : ℕ ↦ ballLaw D L (α / 4) with hP
  have hgood := measurableSet_good (N := N) hG
  refine ⟨(κ ^ ((K + 2) * N) * 2⁻¹) • (P.map (last N K)).restrict (good N G), fun h ↦ ?_,
    fun A f hA hf hinv hacc x hx B hB ↦ ?_⟩
  · -- The last positions have all their differences in `G` with a positive probability.
    have h₁ : P {v | last N K v ∈ good N G} = 0 := by
      have h' := congrArg (fun μ ↦ μ Set.univ) h
      simp only [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, FunLike.coe_zero,
        Pi.zero_apply] at h'
      rw [Measure.map_apply measurable_last hgood] at h'
      exact (mul_eq_zero.1 h').resolve_left (mul_ne_zero (pow_ne_zero _ hκ) (by simp))
    have h₂ : P {v | last N K v ∈ good N G}ᶜ ≤ 2⁻¹ := by
      have hsub : {v | last N K v ∈ good N G}ᶜ ⊆ ⋃ i : Fin N, ⋃ j : Fin N,
          {v : ℕ → Fin D → AddCircle L | j < i ∧ last N K v i - last N K v j ∉ G} := by
        intro v hv
        simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hv
        obtain ⟨i, j, hij, h⟩ := hv
        exact Set.mem_iUnion₂.2 ⟨i, j, hij, h⟩
      have hle (i j : Fin N) :
          P {v : ℕ → Fin D → AddCircle L | j < i ∧ last N K v i - last N K v j ∉ G} ≤ η := by
        have hm : MeasurableSet
            {v : ℕ → Fin D → AddCircle L | j < i ∧ last N K v i - last N K v j ∉ G} := by
          have h : Measurable fun v : ℕ → Fin D → AddCircle L ↦
            v ((K + 1) * N + i) - v ((K + 1) * N + j) := by fun_prop
          exact (MeasurableSet.const (j < i)).inter (h hG.compl)
        have h := measure_inter_le_mul (fun _ : ℕ ↦ ballLaw D L (α / 4)) ((K + 1) * N + j)
          MeasurableSet.univ hm (fun _ _ ↦ by simp) (η := η) fun v ↦ ?_
        · rwa [Set.univ_inter, measure_univ, mul_one] at h
        · refine (measure_mono fun t ht ↦ ?_).trans
            (ballLaw_sub_le hGη hG (v ((K + 1) * N + i)) 0).2
          have h' := ht.2
          have hij : (j : ℕ) < i := ht.1
          rwa [last, last, Function.update_self, Function.update_of_ne (by omega)] at h'
      calc _ ≤ ∑ i : Fin N, ∑ j : Fin N,
            P {v : ℕ → Fin D → AddCircle L | j < i ∧ last N K v i - last N K v j ∉ G} :=
            (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans
              (Finset.sum_le_sum fun i _ ↦ measure_iUnion_fintype_le _ _))
        _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, η :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j
        _ = (N : ℝ≥0∞) * (N * η) := by simp
        _ ≤ (((K + 2) * N : ℕ) : ℝ≥0∞) * (N * η) := by
            gcongr
            exact Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ 2⁻¹ := hηK
    have h₃ : P {v | last N K v ∈ good N G}ᶜ = 1 := (prob_compl_eq_one_iff
      (measurable_last hgood)).2 h₁
    rw [h₃] at h₂
    exact absurd h₂ (by simp)
  · choose w' hw₀ hwK hw using fun j ↦ hK (x j) 0
    set w : Fin N → ℕ → Fin D → AddCircle L := fun j m ↦ w' j (min m K) with hwdef
    have h₁ := half_le (B := B) hα hG hGη hηK (w := w) (x := x) (fun j ↦ by simp [hwdef, hw₀])
      (fun j m ↦ ?_) (fun j m hm ↦ by simp only [hwdef, min_eq_right hm, hwK]) hB
    · have h₂ := pow_mul_le_measure_trajectory (ν := moveNumbers D) (ρ := ballLaw D L (α / 4)) hf
        (fun n ↦ measurable_place (w := w) n) (S := steps α G w) (κ := κ)
        (fun n ↦ measurableSet_steps hG n) hA hinv (fun n y hy C hC ↦ ?_) hx ((K + 2) * N) hB
      · refine le_trans ?_ h₂
        rw [smul_apply, Measure.restrict_apply hB, Set.inter_comm,
          Measure.map_apply measurable_last (hgood.inter hB), smul_eq_mul, mul_assoc]
        gcongr
        exact h₁
      · set i := Fin.ofNat N n with hi
        set a := w i (moved N i n + 1)
        refine le_trans ?_ (volume_le_step hα hc1 hG (hacc n y hy) hC)
        rw [hκdef, mul_assoc]
        gcongr
        refine (mul_le_mul_right (ballLaw_le (α / 4) _) _).trans ?_
        rw [← hb, ← mul_assoc, ENNReal.mul_inv_cancel hb₀ hb₁, one_mul]
        have h := measure_preimage_add (volume : Measure (Fin D → AddCircle L)) a
          {p | (‖p - y i‖ < α ∧ ∀ j, j ≠ i → p - y j ∈ G) ∧ Function.update y i p ∈ C}
        rw [← h]
        refine (congrArg _ (Set.ext fun v ↦ ?_)).le
        simp only [steps, place, Set.mem_ofPred_eq, Set.mem_preimage, Function.update_self]
        rfl
    · simp only [hwdef]
      rcases lt_or_ge m K with hm | hm
      · rw [min_eq_left hm, min_eq_left hm.le]
        exact hw j m
      · rw [min_eq_right hm, min_eq_right (hm.trans m.le_succ), sub_self, norm_zero]
        exact hα4.le

end Metropolis1953
