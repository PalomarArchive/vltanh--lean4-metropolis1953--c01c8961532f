module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.InfinitePi
public import Metropolis1953.Basic.RandomMaps
public import Metropolis1953.Method.Moves

/-! # Section II: a lower bound for the law of the configurations

After a number of sweeps the law of the configuration has a lower bound that does not depend on the
configuration at first: Doeblin's condition. In each sweep every particle moves along a shortest
path to a box of its own, by steps shorter than the maximum displacement, and lands away from the
others. When all particles are in their boxes, which are far from each other, one more sweep puts
each of them at a uniform point of its box. The argument is the same for a potential that is bounded
away from the distance zero and for small rigid spheres: a move that ends at a distance of at least
`δ` from the other particles is allowed with a probability of at least `c`. -/

@[expose] public section

namespace RandomMaps

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U] {f : ℕ → X → U → X}

private lemma measurable_trajectory_right (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) (x : X)
    (n : ℕ) : Measurable fun u : ℕ → U ↦ trajectory f x u n :=
  (measurable_trajectory hf n).comp measurable_prodMk_left

omit [MeasurableSpace X] [MeasurableSpace U] in
/-- The first `n` steps use the first `n` random numbers only. -/
private lemma trajectory_congr (x : X) {u v : ℕ → U} {n : ℕ} (h : ∀ m < n, u m = v m) :
    trajectory f x u n = trajectory f x v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [trajectory]
    rw [ih fun m hm ↦ h m (hm.trans n.lt_succ_self), h n n.lt_succ_self]

variable {ν : Measure U} [IsProbabilityMeasure ν]

/-- The point after `n` steps and the random number of the next step are independent. -/
theorem map_trajectory_prodMk (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) (x : X) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun u ↦ (trajectory f x u n, u n)) =
      ((Measure.infinitePi fun _ : ℕ ↦ ν).map fun u ↦ trajectory f x u n).prod ν := by
  obtain ⟨u₀⟩ : Nonempty U := nonempty_of_isProbabilityMeasure ν
  have hind : IndepFun (fun u : ℕ → U ↦ trajectory f x u n) (fun u ↦ u n)
      (Measure.infinitePi fun _ : ℕ ↦ ν) := by
    have h := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ ↦ id)
      fun _ ↦ measurable_id).indepFun_finset (Finset.range n) {n} (by simp)
      fun i ↦ measurable_pi_apply i
    let e (r : Finset.range n → U) (m : ℕ) : U := if h : m ∈ Finset.range n then r ⟨m, h⟩ else u₀
    have he : Measurable e := by
      refine Measurable.of_eval fun m ↦ ?_
      by_cases hm : m ∈ Finset.range n
      · simpa only [e, dite_eq_left hm] using measurable_pi_apply _
      · simpa only [e, dite_eq_right hm] using measurable_const
    have hev : Measurable fun r : ({n} : Finset ℕ) → U ↦ r ⟨n, Finset.mem_singleton_self n⟩ :=
      measurable_pi_apply _
    have h' := h.comp (φ := fun r ↦ trajectory f x (e r) n)
      (ψ := fun r : ({n} : Finset ℕ) → U ↦ r ⟨n, Finset.mem_singleton_self n⟩)
      ((measurable_trajectory_right hf x n).comp he) hev
    convert h' using 1
    · funext u
      refine trajectory_congr x fun m hm ↦ ?_
      simp [e, hm]
    · rfl
  rw [hind.map_prod_eq_prod_map_map (measurable_trajectory_right hf x n).aemeasurable
    (measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval]

/-- The law of the point after the step `n`, in terms of its law before the step. -/
theorem measure_trajectory_succ (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) (x : X) (n : ℕ)
    {B : Set X} (hB : MeasurableSet B) :
    Measure.infinitePi (fun _ : ℕ ↦ ν) {u | trajectory f x u (n + 1) ∈ B} =
      ∫⁻ z, ν {v | f n z v ∈ B}
        ∂(Measure.infinitePi fun _ : ℕ ↦ ν).map fun u ↦ trajectory f x u n := by
  have hB' : MeasurableSet {z : X × U | f n z.1 z.2 ∈ B} := hf n hB
  have h := map_trajectory_prodMk (ν := ν) hf x n
  have h' := congrArg (fun μ ↦ μ {z : X × U | f n z.1 z.2 ∈ B}) h
  simp only at h'
  rw [Measure.map_apply ((measurable_trajectory_right hf x n).prodMk (measurable_pi_apply n)) hB',
    Measure.prod_apply hB'] at h'
  exact h'

/-- A lower bound `ρ` for the law of the point after `n` steps gives one after `n + 1` steps. -/
theorem lintegral_le_measure_trajectory_succ (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2)
    {x : X} {n : ℕ} {ρ : Measure X}
    (hρ : ρ ≤ (Measure.infinitePi fun _ : ℕ ↦ ν).map fun u ↦ trajectory f x u n) {B : Set X}
    (hB : MeasurableSet B) :
    ∫⁻ z, ν {v | f n z v ∈ B} ∂ρ ≤
      Measure.infinitePi (fun _ : ℕ ↦ ν) {u | trajectory f x u (n + 1) ∈ B} := by
  rw [measure_trajectory_succ hf x n hB]
  exact lintegral_mono' hρ le_rfl

/-- If each step carries the points of `S n` into `S (n + 1)` with probability at least `q`, the
point is in `S n` after `n` steps with probability at least `qⁿ`. -/
theorem pow_le_measure_trajectory (hf : ∀ n, Measurable fun z : X × U ↦ f n z.1 z.2) {S : ℕ → Set X}
    (hS : ∀ n, MeasurableSet (S n)) {q : ℝ≥0∞}
    (h : ∀ n, ∀ z ∈ S n, q ≤ ν {v | f n z v ∈ S (n + 1)}) {x : X} (hx : x ∈ S 0) (n : ℕ) :
    q ^ n ≤ Measure.infinitePi (fun _ : ℕ ↦ ν) {u | trajectory f x u n ∈ S n} := by
  induction n with
  | zero => simp [trajectory, hx]
  | succ n ih =>
    rw [measure_trajectory_succ hf x n (hS (n + 1)), pow_succ']
    calc q * q ^ n
        ≤ q * (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun u ↦ trajectory f x u n) (S n) := by
          rw [Measure.map_apply (measurable_trajectory_right hf x n) (hS n)]
          gcongr
          exact ih
      _ = ∫⁻ _ in S n, q ∂(Measure.infinitePi fun _ : ℕ ↦ ν).map fun u ↦ trajectory f x u n := by
          rw [setLIntegral_const]
      _ ≤ _ := (setLIntegral_mono' (hS n) (h n)).trans (setLIntegral_le_lintegral _ _)

/-- A point with independent coordinates keeps its law when a coordinate is replaced by an
independent one with the same law. -/
theorem measurePreserving_update {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) :
    MeasurePreserving (fun p : (∀ i, α i) × α i ↦ Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  have hm : Measurable fun p : (∀ i, α i) × α i ↦ Function.update p.1 i p.2 := by
    refine .of_eval fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simpa using measurable_snd
    · simp only [Function.update_of_ne hj]
      fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hs)]
  have h : (fun p : (∀ i, α i) × α i ↦ Function.update p.1 i p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.update s i Set.univ) ×ˢ s i := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_prod]
    constructor
    · refine fun h ↦ ⟨fun j ↦ ?_, by simpa using h i⟩
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using h j
    · rintro ⟨h₁, h₂⟩ j
      rcases eq_or_ne j i with rfl | hj
      · simpa using h₂
      · simpa [hj] using h₁ j
  rw [h, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j ↦ μ j (s j)) (Finset.mem_univ i), Function.update_self,
    measure_univ, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

end RandomMaps

namespace Metropolis1953

open MeasureTheory ProbabilityTheory Filter RandomMaps
open scoped ENNReal

variable {D N : ℕ} {L : ℝ}

/-- The distance of two particles is at least the largest distance of their coordinates. -/
private lemma norm_sub_le_minDist (a b : Fin D → AddCircle L) : ‖a - b‖ ≤ minDist a b := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k ↦ ?_
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun k ↦ ‖a k - b k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ k)

/-- The distance of two particles is a measurable function of their positions. -/
theorem measurable_minDist {Ω : Type*} [MeasurableSpace Ω] {a b : Ω → Fin D → AddCircle L}
    (ha : Measurable a) (hb : Measurable b) : Measurable fun ω ↦ minDist (a ω) (b ω) := by
  unfold minDist
  fun_prop

/-- The energy is a measurable function of the configuration. -/
theorem measurable_energy {V : ℝ → ℝ} (hV : Measurable V) :
    Measurable (energy V : Configuration D N L → ℝ) :=
  .const_mul (Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
    hV.comp (measurable_minDist (measurable_pi_apply i) (measurable_pi_apply j))) _

/-- The displaced configuration is a measurable function of the configuration and the random
numbers. -/
theorem measurable_displaced (α : ℝ) (i : Fin N) :
    Measurable fun z : Configuration D N L × ((Fin D → ℝ) × ℝ) ↦ displaced α i z.1 z.2.1 := by
  refine .of_eval fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hj
  · simp only [displaced, Function.update_self]
    refine .of_eval fun k ↦ ?_
    have h : Measurable fun z : Configuration D N L × ((Fin D → ℝ) × ℝ) ↦
        ((α * z.2.1 k : ℝ) : AddCircle L) := AddCircle.measurable_mk'.comp (by fun_prop)
    exact Measurable.add (by fun_prop) h
  · simp only [displaced, Function.update_of_ne hj]
    fun_prop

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

/-- Centres of boxes for the particles, at distances of at least `L / N`. -/
private lemma exists_centres (hL : 0 < L) (hD : 0 < D) (N : ℕ) [NeZero N] :
    ∃ c : Fin N → Fin D → AddCircle L, ∀ i j, i ≠ j → L / N ≤ ‖c i - c j‖ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine ⟨fun i _ ↦ ((i : ℕ) * (L / N) : ℝ), fun i j hij ↦ ?_⟩
  refine le_trans ?_ (norm_le_pi_norm _ (⟨0, hD⟩ : Fin D))
  simp only [Pi.sub_apply, ← AddCircle.coe_sub]
  rw [AddCircle.norm_eq]
  set r := round (L⁻¹ * ((i : ℕ) * (L / N) - (j : ℕ) * (L / N)))
  have h : ((i : ℕ) * (L / N) - (j : ℕ) * (L / N) - r * L : ℝ) =
      ((i : ℤ) - (j : ℤ) - r * N : ℤ) * (L / N) := by
    push_cast; field_simp
  have h' : (i : ℤ) - (j : ℤ) - r * N ≠ 0 := by
    intro h0
    have hi := i.2
    have hj := j.2
    have hij' : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    have hr : r = 0 := by
      by_contra hr
      have : (N : ℤ) ≤ |r * N| := by
        rw [abs_mul, Nat.abs_cast]
        exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hr)
      rw [le_abs] at this
      omega
    rw [hr] at h0
    omega
  rw [h, abs_mul, abs_of_pos (div_pos hL hN)]
  refine le_mul_of_one_le_left (div_pos hL hN).le ?_
  exact_mod_cast Int.one_le_abs h'

/-- The random numbers of a move have a probability law. -/
instance isProbabilityMeasure_moveNumbers (D : ℕ) :
    IsProbabilityMeasure (moveNumbers D) := by
  have h₁ : IsProbabilityMeasure (volume[|Set.Ioo (-1 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  have h₂ : IsProbabilityMeasure (volume[|Set.Ioo (0 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  unfold moveNumbers
  infer_instance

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

/-- The volume of a box of side `2 β`. -/
private lemma volume_box {β : ℝ} (hβ : 0 ≤ β) (hβL : 2 * β ≤ L) (w : Fin D → AddCircle L) :
    volume (Metric.closedBall w β) = ENNReal.ofReal (2 * β) ^ D := by
  rw [volume_pi_closedBall _ hβ]
  simp only [AddCircle.volume_closedBall, min_eq_right hβL, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The points of the box of side `2 β` around `w` at a distance of at least `δ` from the particles
other than `i`. -/
private noncomputable def landing (β δ : ℝ) (i : Fin N) (x : Configuration D N L)
    (w : Fin D → AddCircle L) : Set (Fin D → AddCircle L) :=
  Metric.closedBall w β ∩ {y | ∀ j, j ≠ i → δ ≤ minDist y (x j)}

omit [Fact (0 < L)] in
private lemma measurableSet_landing (β δ : ℝ) (i : Fin N) (x : Configuration D N L)
    (w : Fin D → AddCircle L) : MeasurableSet (landing β δ i x w) := by
  refine Metric.isClosed_closedBall.measurableSet.inter ?_
  have h : {y : Fin D → AddCircle L | ∀ j, j ≠ i → δ ≤ minDist y (x j)} =
      ⋂ j, ⋂ (_ : j ≠ i), {y | δ ≤ minDist y (x j)} := by
    ext y; simp
  rw [h]
  exact .iInter fun j ↦ .iInter fun _ ↦
    measurableSet_le measurable_const (measurable_minDist measurable_id measurable_const)

/-- The particles other than `i` take at most half of the box. -/
private lemma volume_landing [NeZero N] (hD : 0 < D) {β : ℝ} (hβ : 0 < β) (hβL : 2 * β ≤ L)
    (i : Fin N) (x : Configuration D N L) (w : Fin D → AddCircle L) :
    ENNReal.ofReal ((2 * β) ^ D / 2) ≤ volume (landing β (β / (2 * N)) i x w) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hδ : 0 < β / (2 * N) := by positivity
  have hδβ : β / (2 * N) ≤ β := div_le_self hβ.le (by linarith)
  have hsub : Metric.closedBall w β ⊆
      landing β (β / (2 * N)) i x w ∪ ⋃ j, Metric.closedBall (x j) (β / (2 * N)) := by
    intro y hy
    by_cases h : ∀ j, j ≠ i → β / (2 * N) ≤ minDist y (x j)
    · exact .inl ⟨hy, h⟩
    · push Not at h
      obtain ⟨j, -, hj⟩ := h
      refine .inr (Set.mem_iUnion.2 ⟨j, ?_⟩)
      rw [mem_closedBall_iff_norm]
      exact (norm_sub_le_minDist _ _).trans hj.le
  have h1 := (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_iUnion_fintype_le (volume : Measure (Fin D → AddCircle L)) _)))
  simp only [volume_box hβ.le hβL, volume_box hδ.le (by linarith : 2 * (β / (2 * N)) ≤ L),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : (N : ℝ≥0∞) * ENNReal.ofReal (2 * (β / (2 * N))) ^ D ≤
      ENNReal.ofReal ((2 * β) ^ D / 2) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (2 * (β / (2 * N)) : ℝ) = 2 * β * (1 / (2 * N)) := by ring
    have h4 : (1 / (2 * N) : ℝ) ^ D ≤ 1 / (2 * N) :=
      pow_le_of_le_one (by positivity) (by rw [div_le_one (by positivity)]; linarith) hD.ne'
    rw [h3, mul_pow]
    calc (N : ℝ) * ((2 * β) ^ D * (1 / (2 * N)) ^ D)
        ≤ N * ((2 * β) ^ D * (1 / (2 * N))) := by gcongr
      _ = (2 * β) ^ D / 2 := by field_simp
  have h5 : ENNReal.ofReal (2 * β) ^ D =
      ENNReal.ofReal ((2 * β) ^ D / 2) + ENNReal.ofReal ((2 * β) ^ D / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
      ENNReal.ofReal_pow (by positivity)]
  rw [h5] at h1
  exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (h1.trans (add_le_add le_rfl h2))

/-- The number of moves that the particle `j` has made after `n` moves. -/
private def moved (N : ℕ) (j : Fin N) (n : ℕ) : ℕ := (n + (N - 1 - j)) / N

private lemma moved_zero (j : Fin N) : moved N j 0 = 0 := by
  have := j.2
  exact Nat.div_eq_of_lt (by omega)

private lemma moved_mul (j : Fin N) (K : ℕ) : moved N j (K * N) = K := by
  have := j.2
  rw [moved, add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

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

omit [Fact (0 < L)] in
private lemma measurableSet_boxes (β : ℝ) (b : Configuration D N L) :
    MeasurableSet {z : Configuration D N L | ∀ j, ‖z j - b j‖ ≤ β} := by
  have h : {z : Configuration D N L | ∀ j, ‖z j - b j‖ ≤ β} =
      Set.univ.pi fun j ↦ Metric.closedBall (b j) β := by
    ext z; simp [dist_eq_norm]
  rw [h]
  exact .univ_pi fun _ ↦ measurableSet_closedBall

omit [Fact (0 < L)] in
/-- Points of the boxes of two particles are far from each other. -/
private lemma le_minDist_of_boxes [NeZero N] {β : ℝ} (hβ : 0 ≤ β) (hβN : β ≤ L / (4 * N))
    {b₁ b₂ y z : Fin D → AddCircle L} (hb : L / N ≤ ‖b₁ - b₂‖) (hy : ‖y - b₁‖ ≤ β)
    (hz : ‖z - b₂‖ ≤ β) : β / (2 * N) ≤ minDist y z := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have h1 : β / (2 * N) ≤ β := div_le_self hβ (by linarith)
  have h2 : L / (4 * N) = L / N / 4 := by rw [div_div, mul_comm]
  have h3 : ‖b₁ - b₂‖ ≤ ‖b₁ - y‖ + ‖y - z‖ + ‖z - b₂‖ := by
    calc _ = ‖(b₁ - y) + (y - z) + (z - b₂)‖ := by congr 1; abel
      _ ≤ _ := norm_add₃_le
  rw [norm_sub_rev b₁ y] at h3
  exact le_trans (by linarith) (norm_sub_le_minDist y z)

/-- The law of independent particles, each of them uniform in the box of side `2 β` around `b j`. -/
private noncomputable def boxLaw (β : ℝ) (b : Configuration D N L) :
    Measure (Configuration D N L) :=
  Measure.pi fun j ↦ volume[|Metric.closedBall (b j) β]

private lemma isProbabilityMeasure_box {β : ℝ} (hβ : 0 < β) (hβL : 2 * β ≤ L)
    (b : Fin D → AddCircle L) : IsProbabilityMeasure (volume[|Metric.closedBall b β]) := by
  refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;> rw [volume_box hβ.le hβL]
  · exact pow_ne_zero _ (by simpa using hβ)
  · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

/-- The configuration `x` with the first `k` particles at their places in `y`. -/
private def mix (k : ℕ) (x y : Configuration D N L) : Configuration D N L :=
  fun j ↦ if (j : ℕ) < k then y j else x j

omit [Fact (0 < L)] in
private lemma measurable_mix (k : ℕ) :
    Measurable fun p : Configuration D N L × Configuration D N L ↦ mix k p.1 p.2 := by
  refine .of_eval fun j ↦ ?_
  by_cases h : (j : ℕ) < k
  · simp only [mix, h, ite_true]; fun_prop
  · simp only [mix, h, ite_false]; fun_prop

omit [Fact (0 < L)] in
private lemma mix_succ_update {k : ℕ} (hk : k < N) (x y : Configuration D N L)
    (v : Fin D → AddCircle L) :
    mix (k + 1) x (Function.update y ⟨k, hk⟩ v) = Function.update (mix k x y) ⟨k, hk⟩ v := by
  funext j
  rcases eq_or_ne j ⟨k, hk⟩ with rfl | hj
  · simp [mix]
  · have hj' : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
    have h : (j : ℕ) < k + 1 ↔ (j : ℕ) < k := by omega
    simp only [mix, Function.update_of_ne hj, h]

section Law

variable [NeZero N] {α δ c β : ℝ} {A : Set (Configuration D N L)}
  {f : ℕ → Configuration D N L → (Fin D → ℝ) × ℝ → Configuration D N L}

/-- **One move.** The lower bound for the probability that the particle lands in a part of the set
`T`, whose points are far from the other particles. -/
private lemma volume_le_step (hα : 0 < α) (hc1 : c ≤ 1)
    (hacc : ∀ n, ∀ x ∈ A, ∀ u, u.2 < c →
      (∀ j, j ≠ Fin.ofNat N n →
        δ ≤ minDist (displaced α (Fin.ofNat N n) x u.1 (Fin.ofNat N n)) (x j)) →
      f n x u = displaced α (Fin.ofNat N n) x u.1)
    {n : ℕ} {x : Configuration D N L} (hx : x ∈ A) {T : Set (Fin D → AddCircle L)}
    (hT : MeasurableSet T) (hTα : ∀ y ∈ T, ‖y - x (Fin.ofNat N n)‖ < α)
    (hTδ : ∀ y ∈ T, ∀ j, j ≠ Fin.ofNat N n → δ ≤ minDist y (x j))
    {B : Set (Configuration D N L)} (hB : MeasurableSet B) :
    ENNReal.ofReal c * (ENNReal.ofReal (2 * α) ^ D)⁻¹ *
        volume (T ∩ {y | Function.update x (Fin.ofNat N n) y ∈ B}) ≤
      moveNumbers D {u | f n x u ∈ B} := by
  set i := Fin.ofNat N n
  have hup : Measurable fun y ↦ Function.update x i y := measurable_update x
  have h := volume_le_moveNumbers hα (x i) (hT.inter (hup hB)) fun y hy k ↦
    (norm_le_pi_norm (y - x i) k).trans_lt (hTα y hy.1)
  rw [mul_assoc]
  refine (mul_le_mul_right h _).trans ?_
  refine (moveNumbers_inter hc1 {ξ : Fin D → ℝ | (fun k ↦ x i k + (α * ξ k : ℝ)) ∈
    T ∩ {y | Function.update x i y ∈ B}}).ge.trans (measure_mono ?_)
  rintro u ⟨huc, huT, huB⟩
  have hu : f n x u = displaced α i x u.1 := by
    refine hacc n x hx u huc fun j hj ↦ ?_
    have := hTδ _ huT j hj
    simpa only [displaced, Function.update_self] using this
  change f n x u ∈ B
  rw [hu]
  exact huB

/-- **The travel to the boxes.** In each sweep every particle lands in the box around its next
waypoint, away from the other particles. -/
private lemma travel (hD : 0 < D) (hα : 0 < α) (hβ : 0 < β) (hβα : β ≤ α / 4) (hβL : 2 * β ≤ L)
    (hc1 : c ≤ 1) (hA : MeasurableSet A) (hf : ∀ n, Measurable fun z : _ × _ ↦ f n z.1 z.2)
    (hinv : ∀ n, ∀ x ∈ A, ∀ u, f n x u ∈ A)
    (hacc : ∀ n, ∀ x ∈ A, ∀ u, u.2 < c →
      (∀ j, j ≠ Fin.ofNat N n →
        β / (2 * N) ≤ minDist (displaced α (Fin.ofNat N n) x u.1 (Fin.ofNat N n)) (x j)) →
      f n x u = displaced α (Fin.ofNat N n) x u.1)
    {x : Configuration D N L} (hx : x ∈ A) {w : Fin N → ℕ → Fin D → AddCircle L}
    (hw0 : ∀ j, w j 0 = x j) (hw : ∀ j m, ‖w j (m + 1) - w j m‖ ≤ α / 4) (K : ℕ) :
    (ENNReal.ofReal c * (ENNReal.ofReal (2 * α) ^ D)⁻¹ *
        ENNReal.ofReal ((2 * β) ^ D / 2)) ^ (K * N) ≤
      Measure.infinitePi (fun _ : ℕ ↦ moveNumbers D)
        {u | trajectory f x u (K * N) ∈ A ∩ {z | ∀ j, ‖z j - w j K‖ ≤ β}} := by
  have h := pow_le_measure_trajectory (ν := moveNumbers D) hf
    (S := fun n ↦ A ∩ {z | ∀ j, ‖z j - w j (moved N j n)‖ ≤ β})
    (fun n ↦ hA.inter (measurableSet_boxes β _))
    (q := ENNReal.ofReal c * (ENNReal.ofReal (2 * α) ^ D)⁻¹ * ENNReal.ofReal ((2 * β) ^ D / 2))
    (fun n z hz ↦ ?_) (x := x) ⟨hx, fun j ↦ by simp [moved_zero, hw0, hβ.le]⟩ (K * N)
  · simpa only [moved_mul] using h
  · set i := Fin.ofNat N n
    set T := landing β (β / (2 * N)) i z (w i (moved N i n + 1))
    have hT := volume_le_step hα hc1 hacc hz.1 (measurableSet_landing β (β / (2 * N)) i z
      (w i (moved N i n + 1))) (fun y hy ↦ ?_) (fun y hy ↦ hy.2)
      (measurableSet_boxes β fun j ↦ w j (moved N j (n + 1)))
    · have h1 : T ∩ {y | Function.update z i y ∈
          {z : Configuration D N L | ∀ j, ‖z j - w j (moved N j (n + 1))‖ ≤ β}} = T := by
        refine Set.inter_eq_left.2 fun y hy j ↦ ?_
        rcases eq_or_ne j i with rfl | hj
        · simpa [moved_succ, i] using mem_closedBall_iff_norm.1 hy.1
        · rw [Function.update_of_ne hj, moved_succ, ite_eq_right hj, add_zero]
          exact hz.2 j
      rw [h1] at hT
      refine (mul_le_mul_right (volume_landing hD hβ hβL i z _) _).trans
        (hT.trans (measure_mono ?_))
      exact fun u hu ↦ ⟨hinv n z hz.1 u, hu⟩
    · have h1 := mem_closedBall_iff_norm.1 hy.1
      have h2 := hw i (moved N i n)
      have h3 := hz.2 i
      rw [norm_sub_rev] at h3
      calc ‖y - z i‖ = ‖(y - w i (moved N i n + 1)) + (w i (moved N i n + 1) - w i (moved N i n)) +
            (w i (moved N i n) - z i)‖ := by congr 1; abel
        _ ≤ β + α / 4 + β := (norm_add₃_le).trans (by gcongr)
        _ < α := by linarith

/-- **The last sweep.** When all particles are in their boxes, each move of the next sweep puts a
particle at a uniform point of its box, with a probability that has a lower bound. -/
private lemma last_sweep (hα : 0 < α) (hβ : 0 < β) (hβα : β ≤ α / 4) (hβL : 2 * β ≤ L)
    (hβN : β ≤ L / (4 * N)) (hc1 : c ≤ 1) (hf : ∀ n, Measurable fun z : _ × _ ↦ f n z.1 z.2)
    (hδA : ∀ x : Configuration D N L, NoOverlap (β / (2 * N)) x → x ∈ A)
    (hacc : ∀ n, ∀ x ∈ A, ∀ u, u.2 < c →
      (∀ j, j ≠ Fin.ofNat N n →
        β / (2 * N) ≤ minDist (displaced α (Fin.ofNat N n) x u.1 (Fin.ofNat N n)) (x j)) →
      f n x u = displaced α (Fin.ofNat N n) x u.1)
    {b : Configuration D N L} (hb : ∀ i j, i ≠ j → L / N ≤ ‖b i - b j‖) (x : Configuration D N L)
    (K : ℕ) {k : ℕ} (hk : k ≤ N) :
    (ENNReal.ofReal c * (ENNReal.ofReal (2 * α) ^ D)⁻¹ * ENNReal.ofReal (2 * β) ^ D) ^ k •
        ((((Measure.infinitePi fun _ : ℕ ↦ moveNumbers D).map fun u ↦
          trajectory f x u (K * N)).restrict {z | ∀ j, ‖z j - b j‖ ≤ β}).prod (boxLaw β b)).map
            (fun p ↦ mix k p.1 p.2) ≤
      (Measure.infinitePi fun _ : ℕ ↦ moveNumbers D).map fun u ↦ trajectory f x u (K * N + k) := by
  have hP := isProbabilityMeasure_box (L := L) (D := D) hβ hβL
  have : IsProbabilityMeasure (boxLaw β b) := by unfold boxLaw; infer_instance
  have htm (n : ℕ) : Measurable fun u : ℕ → (Fin D → ℝ) × ℝ ↦ trajectory f x u n :=
    (measurable_trajectory hf n).comp measurable_prodMk_left
  set κ := ENNReal.ofReal c * (ENNReal.ofReal (2 * α) ^ D)⁻¹
  set S := {z : Configuration D N L | ∀ j, ‖z j - b j‖ ≤ β} with hSdef
  have hS : MeasurableSet S := measurableSet_boxes β b
  set μ := ((Measure.infinitePi fun _ : ℕ ↦ moveNumbers D).map fun u ↦ trajectory f x u (K * N))
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hSΛ : ∀ᵐ y ∂boxLaw β b, y ∈ S := by
    refine ae_all_iff.2 fun j ↦ ?_
    have h : ∀ᵐ v ∂volume[|Metric.closedBall (b j) β], ‖v - b j‖ ≤ β := by
      filter_upwards [ae_cond_mem (μ := volume) measurableSet_closedBall] with v hv
      exact mem_closedBall_iff_norm.1 hv
    exact (measurePreserving_eval (fun j ↦ volume[|Metric.closedBall (b j) β])
      j).quasiMeasurePreserving.ae h
  induction k with
  | zero =>
    have h : (fun p : Configuration D N L × Configuration D N L ↦ mix 0 p.1 p.2) = Prod.fst := by
      funext p j; simp [mix]
    rw [h, Measure.map_fst_prod, measure_univ, one_smul, pow_zero, one_smul, add_zero]
    exact Measure.restrict_le_self
  | succ k ih =>
    have hk' : k < N := hk
    set i : Fin N := ⟨k, hk'⟩
    have hi : Fin.ofNat N (K * N + k) = i := by
      ext; simp [i, Nat.mod_eq_of_lt hk']
    refine Measure.le_iff.2 fun B hB ↦ ?_
    have hg : Measurable fun z ↦ moveNumbers D {u | f (K * N + k) z u ∈ B} :=
      measurable_measure_prodMk_left (hf (K * N + k) hB)
    have hg' : Measurable fun p : Configuration D N L × Configuration D N L ↦
        moveNumbers D {u | f (K * N + k) (mix k p.1 p.2) u ∈ B} := hg.comp (measurable_mix k)
    have h1 := lintegral_le_measure_trajectory_succ hf (ih hk'.le) hB
    rw [lintegral_smul_measure, lintegral_map hg (measurable_mix k),
      lintegral_prod _ hg'.aemeasurable] at h1
    rw [Measure.map_apply (htm _) hB, smul_apply, Measure.map_apply (measurable_mix _) hB,
      Measure.prod_apply (measurable_mix _ hB), smul_eq_mul, pow_succ, mul_assoc,
      ← lintegral_const_mul _ (measurable_measure_prodMk_left (measurable_mix _ hB))]
    refine le_trans (mul_le_mul_right ?_ _) h1
    refine setLIntegral_mono' hS fun z hz ↦ ?_
    have hup : Measurable fun y ↦ mix (k + 1) z y :=
      (measurable_mix (k + 1)).comp measurable_prodMk_left
    have hmp := measurePreserving_update (fun j ↦ volume[|Metric.closedBall (b j) β]) i
    have h2 := hmp.measure_preimage (hup hB).nullMeasurableSet
    have h3 : boxLaw β b (Prod.mk z ⁻¹' ((fun p ↦ mix (k + 1) p.1 p.2) ⁻¹' B)) =
        ∫⁻ y, volume[|Metric.closedBall (b i) β] {v | Function.update (mix k z y) i v ∈ B}
          ∂boxLaw β b := by
      change Measure.pi _ ((fun y ↦ mix (k + 1) z y) ⁻¹' B) = _
      rw [← h2, Measure.prod_apply (hmp.measurable (hup hB))]
      refine lintegral_congr fun y ↦ ?_
      congr 1
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, i, mix_succ_update]
    rw [h3, ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_mono_ae ?_
    filter_upwards [hSΛ] with y hy
    have hzS : mix k z y ∈ S := by
      intro j
      by_cases h : (j : ℕ) < k
      · simpa only [mix, h, ite_true] using hy j
      · simpa only [mix, h, ite_false] using hz j
    have h4 := volume_le_step hα hc1 hacc (n := K * N + k) (x := mix k z y)
      (hδA _ fun i j hij ↦ le_minDist_of_boxes hβ.le hβN (hb i j hij) (hzS i) (hzS j))
      (T := Metric.closedBall (b i) β) measurableSet_closedBall (fun v hv ↦ ?_)
      (fun v hv j hj ↦ ?_) hB
    · refine le_trans (le_of_eq ?_) h4
      rw [cond_apply measurableSet_closedBall, volume_box hβ.le hβL, hi, mul_assoc, mul_assoc,
        ← mul_assoc (_ ^ D), ENNReal.mul_inv_cancel, one_mul, mul_assoc]
      · exact pow_ne_zero _ (by simpa using hβ)
      · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    · rw [hi]
      have h5 := hzS i
      rw [norm_sub_rev] at h5
      calc ‖v - mix k z y i‖ = ‖(v - b i) + (b i - mix k z y i)‖ := by congr 1; abel
        _ ≤ β + β := (norm_add_le _ _).trans (add_le_add (mem_closedBall_iff_norm.1 hv) h5)
        _ < α := by linarith
    · rw [hi] at hj
      exact le_minDist_of_boxes hβ.le hβN (hb i j hj.symm) (mem_closedBall_iff_norm.1 hv) (hzS j)

end Law

/-- **Doeblin's condition for the method.** There is a distance `δ` with the following property. The
maps `f n` displace the particles in succession, at least when the number `ξ₃` of the game of chance
is less than `c` and the particle lands at a distance of at least `δ` from the others. They keep a
set `A` that contains the configurations with all distances at least `δ`. Then the law of the
configuration after `m` sweeps is at least a nonzero measure `φ` that does not depend on the
configuration of `A` at first. The configurations with all distances at least `δ` have a positive
volume. -/
theorem exists_minorization [NeZero N] (hD : 0 < D) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, 0 < volume {x : Configuration D N L | NoOverlap δ x} ∧ ∀ c > 0, c ≤ 1 →
      ∃ m > 0, ∃ φ : Measure (Configuration D N L), φ ≠ 0 ∧
        ∀ (A : Set (Configuration D N L))
          (f : ℕ → Configuration D N L → (Fin D → ℝ) × ℝ → Configuration D N L), MeasurableSet A →
          (∀ n, Measurable fun z : _ × _ ↦ f n z.1 z.2) → (∀ n, ∀ x ∈ A, ∀ u, f n x u ∈ A) →
          (∀ x : Configuration D N L, NoOverlap δ x → x ∈ A) →
          (∀ n, ∀ x ∈ A, ∀ u, u.2 < c →
            (∀ j, j ≠ Fin.ofNat N n →
              δ ≤ minDist (displaced α (Fin.ofNat N n) x u.1 (Fin.ofNat N n)) (x j)) →
            f n x u = displaced α (Fin.ofNat N n) x u.1) →
          ∀ x ∈ A, ∀ B, MeasurableSet B →
            φ B ≤ Measure.infinitePi (fun _ : ℕ ↦ moveNumbers D)
              {u | trajectory f x u (m * N) ∈ B} := by
  have hL : 0 < L := Fact.out
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  obtain ⟨β, hβ, hβα, hβN⟩ : ∃ β > 0, β ≤ α / 4 ∧ β ≤ L / (4 * N) :=
    ⟨min (α / 4) (L / (4 * N)), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hβL : 2 * β ≤ L := by
    have h : L / (4 * N) ≤ L / 4 := by gcongr; linarith
    linarith
  obtain ⟨b, hb⟩ := exists_centres (L := L) hL hD N
  obtain ⟨K, hK⟩ := exists_waypoints hL D (by positivity : 0 < α / 4)
  have hP := isProbabilityMeasure_box (L := L) (D := D) hβ hβL
  have hΛ : IsProbabilityMeasure (boxLaw β b) := by unfold boxLaw; infer_instance
  have hbox : ENNReal.ofReal (2 * β) ^ D ≠ 0 := pow_ne_zero _ (by simpa using hβ)
  refine ⟨β / (2 * N), by positivity, ?_, fun c hc hc1 ↦ ⟨K + 1, K.succ_pos, ?_⟩⟩
  · have h : (Set.univ.pi fun j ↦ Metric.closedBall (b j) β) ⊆
        {x : Configuration D N L | NoOverlap (β / (2 * N)) x} := fun z hz i j hij ↦
      le_minDist_of_boxes hβ.le hβN (hb i j hij) (mem_closedBall_iff_norm.1 (hz i (Set.mem_univ i)))
        (mem_closedBall_iff_norm.1 (hz j (Set.mem_univ j)))
    refine lt_of_lt_of_le ?_ (measure_mono h)
    rw [volume_pi_pi]
    simp only [volume_box hβ.le hβL]
    exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ ↦ hbox)
  set κ := ENNReal.ofReal c * (ENNReal.ofReal (2 * α) ^ D)⁻¹ with hκdef
  have hκ : κ ≠ 0 := mul_ne_zero (by simpa using hc)
    (ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  refine ⟨((κ * ENNReal.ofReal (2 * β) ^ D) ^ N *
    (κ * ENNReal.ofReal ((2 * β) ^ D / 2)) ^ (K * N)) • boxLaw β b, fun h ↦ ?_,
    fun A f hA hf hinv hδA hacc x hx B hB ↦ ?_⟩
  · have h' := congrArg (fun μ ↦ μ Set.univ) h
    have h'' : ENNReal.ofReal ((2 * β) ^ D / 2) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, FunLike.coe_zero,
      Pi.zero_apply] at h'
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero hκ hbox)) (pow_ne_zero _ (mul_ne_zero hκ h'')) h'
  · choose w hw0 hwK hw using fun j ↦ hK (x j) (b j)
    have h1 := travel hD hα hβ hβα hβL hc1 hA hf hinv hacc hx hw0 hw K
    have h2 := Measure.le_iff.1 (last_sweep hα hβ hβα hβL hβN hc1 hf hδA hacc hb x K le_rfl) B hB
    have htm (n : ℕ) : Measurable fun u : ℕ → (Fin D → ℝ) × ℝ ↦ trajectory f x u n :=
      (measurable_trajectory hf n).comp measurable_prodMk_left
    have h3 : (fun p : Configuration D N L × Configuration D N L ↦ mix N p.1 p.2) = Prod.snd := by
      funext p j; simp [mix]
    rw [h3, Measure.map_snd_prod, smul_apply, smul_apply, Measure.restrict_apply_univ,
      Measure.map_apply (htm _) hB, Measure.map_apply (htm _) (measurableSet_boxes β b),
      smul_eq_mul, smul_eq_mul, ← mul_assoc] at h2
    rw [smul_apply, smul_eq_mul, add_mul, one_mul]
    refine le_trans ?_ h2
    gcongr
    refine h1.trans (measure_mono ?_)
    rintro u ⟨-, hu⟩
    simp only [hwK] at hu
    exact hu

end Metropolis1953
