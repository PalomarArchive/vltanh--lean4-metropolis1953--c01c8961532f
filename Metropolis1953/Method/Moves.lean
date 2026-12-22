module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Metropolis1953.Basic.RandomMaps
public import Metropolis1953.Method.Distance

/-! # Section II: the moves

The displacement (3), the chance of a move that increases the energy, the symmetry of the a priori
probabilities, and what the particles can reach. -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory ProbabilityTheory

variable {D N : ℕ} {L : ℝ}

private theorem isProbabilityMeasure_unif {a b : ℝ} (h : a < b) :
    IsProbabilityMeasure (volume[|Set.Ioo a b]) :=
  cond_isProbabilityMeasure_of_finite (by simp [h]) (by simp)

private instance instSymm : IsProbabilityMeasure (volume[|Set.Ioo (-1 : ℝ) 1]) :=
  isProbabilityMeasure_unif (by norm_num)

private instance instUnit : IsProbabilityMeasure (volume[|Set.Ioo (0 : ℝ) 1]) :=
  isProbabilityMeasure_unif (by norm_num)

/-- The random numbers of a move have a probability law. -/
instance isProbabilityMeasure_moveNumbers (D : ℕ) : IsProbabilityMeasure (moveNumbers D) := by
  unfold moveNumbers; infer_instance

private theorem unif_Iio {p : ℝ} (hp : p ≤ 1) :
    (volume[|Set.Ioo (0 : ℝ) 1]) (Set.Iio p) = ENNReal.ofReal p := by
  rw [cond_apply measurableSet_Ioo, Set.Ioo_inter_Iio, min_eq_right hp]
  simp

/-- An affine image of the uniform law on `(-1, 1)` is a uniform law. -/
private theorem map_affine {α : ℝ} (hα : 0 < α) (a : ℝ) :
    (volume[|Set.Ioo (-1 : ℝ) 1]).map (fun t ↦ a + α * t) = volume[|Set.Ioo (a - α) (a + α)] := by
  have hm : Measurable fun t : ℝ ↦ a + α * t := by fun_prop
  have hv (s : Set ℝ) :
      volume ((fun t : ℝ ↦ a + α * t) ⁻¹' s) = ENNReal.ofReal α⁻¹ * volume s := by
    have : (fun t : ℝ ↦ a + α * t) ⁻¹' s = (α * ·) ⁻¹' ((a + ·) ⁻¹' s) := rfl
    rw [this, Real.volume_preimage_mul_left hα.ne', measure_preimage_add, abs_of_pos (inv_pos.2 hα)]
  ext B hB
  have hpre : Set.Ioo (-1 : ℝ) 1 ∩ (fun t ↦ a + α * t) ⁻¹' B =
      (fun t ↦ a + α * t) ⁻¹' (Set.Ioo (a - α) (a + α) ∩ B) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_preimage]
    refine and_congr_left fun _ ↦ ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩ <;> nlinarith [h.1, h.2]
  rw [Measure.map_apply hm hB, cond_apply measurableSet_Ioo, cond_apply measurableSet_Ioo, hpre, hv,
    ← mul_assoc]
  congr 1
  rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by norm_num)]
  rw [show a + α - (a - α) = 2 * α by ring, show (1 : ℝ) - -1 = 2 by norm_num, mul_inv]

/-- **Equation (3)** (`eq:3`), pp. 5 and 6: after the displacement of a particle, it is equally
likely to be anywhere in the square of side `2 α` centred at its original position. -/
theorem equation3 {α : ℝ} (hα : 0 < α) (X : Fin D → ℝ) :
    (moveNumbers D).map (fun u k ↦ X k + α * u.1 k) =
      volume[|Set.univ.pi fun k ↦ Set.Ioo (X k - α) (X k + α)] := by
  have h₁ : (moveNumbers D).map (fun u k ↦ X k + α * u.1 k) =
      (Measure.pi fun _ : Fin D ↦ volume[|Set.Ioo (-1 : ℝ) 1]).map fun ξ k ↦ X k + α * ξ k := by
    have h := (measurePreserving_fst (μ := Measure.pi fun _ : Fin D ↦ volume[|Set.Ioo (-1 : ℝ) 1])
      (ν := volume[|Set.Ioo (0 : ℝ) 1])).map_eq
    rw [← h, Measure.map_map (by fun_prop) measurable_fst]
    rfl
  have h₂ := fun k ↦ isProbabilityMeasure_unif (show X k - α < X k + α by linarith)
  rw [h₁, Measure.pi_map_pi (f := fun k t ↦ X k + α * t) fun k ↦ by fun_prop]
  simp only [map_affine hα]
  refine Measure.pi_eq fun s hs ↦ ?_
  simp only [cond_apply measurableSet_Ioo]
  rw [cond_apply (.univ_pi fun k ↦ measurableSet_Ioo), ← Set.pi_inter_distrib, volume_pi_pi,
    volume_pi_pi, Finset.prod_mul_distrib, ENNReal.prod_inv_distrib]
  intro i _ j _ _
  simp [hα]

/-- **The game of chance** (`II:chance`), p. 6: a move that increases the energy by `ΔE` is allowed
with the probability `exp (-ΔE / kT)`. -/
theorem chance {ΔE kT : ℝ} (hΔ : 0 ≤ ΔE) (hkT : 0 < kT) :
    (moveNumbers D).real {u | u.2 < Real.exp (-ΔE / kT)} = Real.exp (-ΔE / kT) := by
  have h₁ : Real.exp (-ΔE / kT) ≤ 1 := Real.exp_le_one_iff.2 (by
    rw [neg_div]; exact neg_nonpos.2 (by positivity))
  have h : {u : (Fin D → ℝ) × ℝ | u.2 < Real.exp (-ΔE / kT)} =
      Set.univ ×ˢ Set.Iio (Real.exp (-ΔE / kT)) := by ext u; simp
  rw [h, measureReal_def, moveNumbers, Measure.prod_prod, measure_univ, one_mul, unif_Iio h₁,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

private theorem ae_moveNumbers (D : ℕ) :
    ∀ᵐ u ∂moveNumbers D, ∀ k, u.1 k ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h : ∀ᵐ ξ ∂(Measure.pi fun _ : Fin D ↦ volume[|Set.Ioo (-1 : ℝ) 1]),
      ∀ k, ξ k ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [ae_all_iff]
    exact fun k ↦ (measurePreserving_eval _ k).quasiMeasurePreserving.ae
      (ae_cond_mem measurableSet_Ioo)
  exact (measurePreserving_fst (ν := volume[|Set.Ioo (0 : ℝ) 1])).quasiMeasurePreserving.ae h

private theorem norm_coe_mul_le {α t : ℝ} (hα : 0 ≤ α) (ht : |t| ≤ 1) :
    ‖((α * t : ℝ) : AddCircle L)‖ ≤ α := by
  refine (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L)).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hα]
  exact mul_le_of_le_one_right hα ht

/-- **Only the moved particle changes its place** (`II:symmetric`), p. 7: the a priori probability
is zero unless the two states differ only in the position of the particle `i`, and this by at most
`α` in each coordinate. -/
theorem displaced_support {α : ℝ} (hα : 0 ≤ α) (i : Fin N) (x : Configuration D N L) :
    ∀ᵐ u ∂moveNumbers D, (∀ j, j ≠ i → displaced α i x u.1 j = x j) ∧
      ∀ k, ‖displaced α i x u.1 i k - x i k‖ ≤ α := by
  filter_upwards [ae_moveNumbers D] with u hu
  refine ⟨fun j hj ↦ Function.update_of_ne hj _ _, fun k ↦ ?_⟩
  rw [displaced, Function.update_self, add_sub_cancel_left]
  exact norm_coe_mul_le hα (abs_le.2 ⟨(hu k).1.le, (hu k).2.le⟩)

private instance : BorelSpace (Configuration D N L) := Pi.borelSpace

private theorem displaced_eq_add (α : ℝ) (i : Fin N) (x : Configuration D N L) (ξ : Fin D → ℝ) :
    displaced α i x ξ =
      (Function.update 0 i fun k ↦ ((α * ξ k : ℝ) : AddCircle L) : Configuration D N L) + x := by
  ext j k
  rcases eq_or_ne j i with rfl | hj
  · simp [displaced, add_comm]
  · simp [displaced, Function.update_of_ne hj]

private theorem continuous_displaced (α : ℝ) (i : Fin N) :
    Continuous fun z : Configuration D N L × (Fin D → ℝ) ↦ displaced α i z.1 z.2 := by
  refine continuous_fst.update i (continuous_pi fun k ↦ ?_)
  refine (show Continuous fun z : Configuration D N L × (Fin D → ℝ) ↦ z.1 i k by fun_prop).add ?_
  exact (AddCircle.continuous_mk' L).comp (continuous_const.mul
    ((continuous_apply k).comp continuous_snd))

/-- The displaced configuration is a measurable function of the configuration and the random
numbers. -/
theorem measurable_displaced (α : ℝ) (i : Fin N) :
    Measurable fun z : Configuration D N L × ((Fin D → ℝ) × ℝ) ↦ displaced α i z.1 z.2.1 :=
  (continuous_displaced α i).measurable.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

private theorem displaced_neg (α : ℝ) (i : Fin N) (x : Configuration D N L) (ξ : Fin D → ℝ) :
    displaced α i (displaced α i x ξ) (-ξ) = x := by
  ext j k
  rcases eq_or_ne j i with rfl | hj
  · simp [displaced]
  · simp [displaced, Function.update_of_ne hj]

variable [Fact (0 < L)]

/-- The displacement by a given `α ξ` preserves the volume. -/
private theorem measurePreserving_displaced (α : ℝ) (i : Fin N) (ξ : Fin D → ℝ) :
    MeasurePreserving fun x : Configuration D N L ↦ displaced α i x ξ := by
  simp only [displaced_eq_add]
  exact measurePreserving_add_left volume _

/-- The law of the random numbers of a move does not change when the displacement changes its
sign. -/
private theorem measurePreserving_neg_fst (D : ℕ) :
    MeasurePreserving (fun u : (Fin D → ℝ) × ℝ ↦ (-u.1, u.2)) (moveNumbers D) (moveNumbers D) := by
  have h₁ : MeasurePreserving (fun t : ℝ ↦ -t) (volume[|Set.Ioo (-1 : ℝ) 1])
      (volume[|Set.Ioo (-1 : ℝ) 1]) := by
    refine ⟨measurable_neg, ?_⟩
    ext B hB
    have hpre : Set.Ioo (-1 : ℝ) 1 ∩ (fun t : ℝ ↦ -t) ⁻¹' B =
        (fun t ↦ -t) ⁻¹' (Set.Ioo (-1) 1 ∩ B) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_preimage]
      constructor <;> rintro ⟨⟨_, _⟩, h⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h⟩
    rw [Measure.map_apply measurable_neg hB, cond_apply measurableSet_Ioo,
      cond_apply measurableSet_Ioo, hpre, (Measure.measurePreserving_neg volume).measure_preimage
      (measurableSet_Ioo.inter hB).nullMeasurableSet]
  exact (measurePreserving_pi _ _ fun _ ↦ h₁).prod (.id _)

/-- The configurations before and after a displacement can be interchanged. -/
private theorem lintegral_displaced_swap (α : ℝ) (i : Fin N)
    {h : Configuration D N L × Configuration D N L × ℝ → ENNReal} (hh : Measurable h) :
    ∫⁻ x, ∫⁻ u, h (x, displaced α i x u.1, u.2) ∂moveNumbers D =
      ∫⁻ x, ∫⁻ u, h (displaced α i x u.1, x, u.2) ∂moveNumbers D := by
  have hd := measurable_displaced (D := D) (L := L) α i
  have h₁ : Measurable fun z : Configuration D N L × ((Fin D → ℝ) × ℝ) ↦
      h (z.1, displaced α i z.1 z.2.1, z.2.2) :=
    hh.comp (measurable_fst.prodMk (hd.prodMk (measurable_snd.comp measurable_snd)))
  have h₂ : Measurable fun z : Configuration D N L × ((Fin D → ℝ) × ℝ) ↦
      h (displaced α i z.1 z.2.1, z.1, z.2.2) :=
    hh.comp (hd.prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hs := lintegral_lintegral_swap (μ := volume) (ν := moveNumbers D)
    (f := fun (x : Configuration D N L) u ↦ h (displaced α i x u.1, x, u.2)) h₂.aemeasurable
  rw [lintegral_lintegral_swap h₁.aemeasurable, hs, ← (measurePreserving_neg_fst D).lintegral_comp
      (f := fun u ↦ ∫⁻ x, h (displaced α i x u.1, x, u.2)) h₂.lintegral_prod_left']
  refine lintegral_congr fun u ↦ ?_
  have hm : Measurable fun x ↦ h (displaced α i x (-u.1), x, u.2) :=
    h₂.comp (measurable_id.prodMk (measurable_const (a := (-u.1, u.2))))
  rw [← (measurePreserving_displaced α i u.1).lintegral_comp hm]
  simp only [displaced_neg]

/-- **The a priori probabilities are symmetric** (`II:symmetric`), p. 7: `P_rs = P_sr`. A
displacement carries as much of the volume of `A` into `B` as of the volume of `B` into `A`. -/
theorem displaced_symmetric (α : ℝ) (i : Fin N) {A B : Set (Configuration D N L)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, moveNumbers D {u | displaced α i x u.1 ∈ B} =
      ∫⁻ x in B, moveNumbers D {u | displaced α i x u.1 ∈ A} := by
  have hd := measurable_displaced (D := D) (L := L) α i
  have key : ∀ {A B : Set (Configuration D N L)}, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in A, moveNumbers D {u | displaced α i x u.1 ∈ B} =
        ∫⁻ x, ∫⁻ u, A.indicator 1 x * B.indicator 1 (displaced α i x u.1) ∂moveNumbers D := by
    intro A B hA hB
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    have hm : MeasurableSet {u : (Fin D → ℝ) × ℝ | displaced α i x u.1 ∈ B} :=
      hd.comp measurable_prodMk_left hB
    have hm' : Measurable fun u : (Fin D → ℝ) × ℝ ↦
        B.indicator (1 : Configuration D N L → ENNReal) (displaced α i x u.1) :=
      (measurable_one.indicator hB).comp (hd.comp measurable_prodMk_left)
    rw [lintegral_const_mul _ hm']
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
      rw [← lintegral_indicator_one hm]
      rfl
    · simp [hx]
  rw [key hA hB, key hB hA, lintegral_displaced_swap α i
    (h := fun z ↦ A.indicator 1 z.1 * B.indicator 1 z.2.1)
    (((measurable_one.indicator hA).comp measurable_fst).mul
      ((measurable_one.indicator hB).comp (measurable_fst.comp measurable_snd)))]
  simp only [mul_comm]

/-- The states and the random number for which a move is allowed. -/
private def allowedSet (V : ℝ → ℝ) (kT : ℝ) : Set (Configuration D N L × Configuration D N L × ℝ) :=
  {z | energy V z.2.1 ≤ energy V z.1 ∨ z.2.2 < Real.exp (-(energy V z.2.1 - energy V z.1) / kT)}

omit [Fact (0 < L)] in
private theorem measurableSet_allowedSet {V : ℝ → ℝ} (hV : Measurable V) (kT : ℝ) :
    MeasurableSet (allowedSet V kT : Set (Configuration D N L × Configuration D N L × ℝ)) := by
  have hE := measurable_energy (D := D) (N := N) (L := L) hV
  have h₁ : Measurable fun z : Configuration D N L × Configuration D N L × ℝ ↦ energy V z.1 :=
    hE.comp measurable_fst
  have h₂ : Measurable fun z : Configuration D N L × Configuration D N L × ℝ ↦ energy V z.2.1 :=
    hE.comp (measurable_fst.comp measurable_snd)
  exact (measurableSet_le h₂ h₁).union (measurableSet_lt (measurable_snd.comp measurable_snd)
    (Real.measurable_exp.comp ((h₂.sub h₁).neg.div_const kT)))

omit [Fact (0 < L)] in
/-- The configuration after a move is a measurable function of the configuration and the random
numbers. -/
theorem measurable_move {V : ℝ → ℝ} (hV : Measurable V) (kT α : ℝ) (i : Fin N) :
    Measurable fun z : Configuration D N L × ((Fin D → ℝ) × ℝ) ↦ move V kT α i z.1 z.2 := by
  have hd := measurable_displaced (D := D) (L := L) α i
  exact Measurable.ite ((measurable_fst.prodMk (hd.prodMk (measurable_snd.comp measurable_snd)))
    (measurableSet_allowedSet hV kT)) hd measurable_fst

/-- The rate of the allowed moves between two states with the energies `p` and `q` is the smaller
one of their weights. -/
private theorem lintegral_allowed {kT : ℝ} (hkT : 0 < kT) (p q : ℝ) :
    ∫⁻ η, {η | q ≤ p ∨ η < Real.exp (-(q - p) / kT)}.indicator
        (fun _ ↦ ENNReal.ofReal (Real.exp (-p / kT))) η ∂(volume[|Set.Ioo (0 : ℝ) 1]) =
      min (ENNReal.ofReal (Real.exp (-p / kT))) (ENNReal.ofReal (Real.exp (-q / kT))) := by
  rcases le_or_gt q p with h | h
  · have h₁ : -p / kT ≤ -q / kT := by gcongr
    simp [h, min_eq_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h₁))]
  · have h₁ : -q / kT ≤ -p / kT := by gcongr
    have h₂ : Real.exp (-(q - p) / kT) ≤ 1 := Real.exp_le_one_iff.2 (by
      rw [neg_div]; exact neg_nonpos.2 (div_nonneg (by linarith) hkT.le))
    have h₃ : {η | q ≤ p ∨ η < Real.exp (-(q - p) / kT)} = Set.Iio (Real.exp (-(q - p) / kT)) := by
      ext η; simp [h.not_ge]
    rw [min_eq_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h₁)), h₃,
      lintegral_indicator_const measurableSet_Iio, unif_Iio h₂,
      ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
    congr 2
    ring

/-- **The canonical distribution is stationary** (`II:canonical-stationary`): a move of any
particle leaves it unchanged. -/
theorem move_stationary {V : ℝ → ℝ} (hV : Measurable V) {kT : ℝ} (hkT : 0 < kT) (α : ℝ) (i : Fin N)
    {B : Set (Configuration D N L)} (hB : MeasurableSet B) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-energy V x / kT)) * moveNumbers D {u | move V kT α i x u ∈ B} =
      ∫⁻ x in B, ENNReal.ofReal (Real.exp (-energy V x / kT)) := by
  classical
  set e : Configuration D N L → ENNReal :=
    fun x ↦ ENNReal.ofReal (Real.exp (-energy V x / kT)) with he
  have hem : Measurable e :=
    ((Real.measurable_exp.comp ((measurable_energy hV).neg.div_const kT))).ennreal_ofReal
  have hd := measurable_displaced (D := D) (L := L) α i
  have hS := measurableSet_allowedSet (D := D) (N := N) (L := L) hV kT
  set 𝒜 : Set (Configuration D N L × Configuration D N L × ℝ) := allowedSet V kT with h𝒜
  -- The weight of the allowed moves and that of the forbidden ones.
  set w : Configuration D N L × Configuration D N L × ℝ → ENNReal :=
    𝒜.indicator fun z ↦ e z.1 with hw
  set w' : Configuration D N L × Configuration D N L × ℝ → ENNReal :=
    𝒜ᶜ.indicator fun z ↦ e z.1 with hw'
  have hwm : Measurable w := (hem.comp measurable_fst).indicator hS
  have hwm' : Measurable w' := (hem.comp measurable_fst).indicator hS.compl
  have hBm : Measurable (B.indicator (1 : Configuration D N L → ENNReal)) :=
    measurable_one.indicator hB
  have ht : Measurable fun z : Configuration D N L × ((Fin D → ℝ) × ℝ) ↦
      (z.1, displaced α i z.1 z.2.1, z.2.2) :=
    measurable_fst.prodMk (hd.prodMk (measurable_snd.comp measurable_snd))
  have ht' : Measurable fun z : Configuration D N L × ((Fin D → ℝ) × ℝ) ↦
      (displaced α i z.1 z.2.1, z.1, z.2.2) :=
    hd.prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hrate : ∀ x y, ∫⁻ η, w (x, y, η) ∂(volume[|Set.Ioo (0 : ℝ) 1]) = min (e x) (e y) := by
    intro x y
    rw [he, ← lintegral_allowed hkT]
    refine lintegral_congr fun η ↦ ?_
    by_cases hη : energy V y ≤ energy V x ∨ η < Real.exp (-(energy V y - energy V x) / kT)
    · have hη' : (x, y, η) ∈ 𝒜 := hη
      simp only [hw, Set.indicator_of_mem hη']
      rw [Set.indicator_of_mem hη]
    · have hη' : (x, y, η) ∉ 𝒜 := hη
      simp only [hw, Set.indicator_of_notMem hη']
      rw [Set.indicator_of_notMem hη]
  -- The allowed moves carry as much weight in one direction as in the other.
  have hswap : ∫⁻ x, ∫⁻ u, w (x, displaced α i x u.1, u.2) *
        B.indicator 1 (displaced α i x u.1) ∂moveNumbers D =
      ∫⁻ x, ∫⁻ u, w (x, displaced α i x u.1, u.2) * B.indicator 1 x ∂moveNumbers D := by
    rw [lintegral_displaced_swap α i (h := fun z ↦ w z * B.indicator 1 z.2.1)
      (hwm.mul (hBm.comp (measurable_fst.comp measurable_snd)))]
    refine lintegral_congr fun x ↦ ?_
    dsimp only
    have h₁ : Measurable fun u : (Fin D → ℝ) × ℝ ↦ w (displaced α i x u.1, x, u.2) :=
      hwm.comp (ht'.comp measurable_prodMk_left)
    have h₂ : Measurable fun u : (Fin D → ℝ) × ℝ ↦ w (x, displaced α i x u.1, u.2) :=
      hwm.comp (ht.comp measurable_prodMk_left)
    rw [lintegral_mul_const _ h₁, lintegral_mul_const _ h₂, moveNumbers,
      lintegral_prod _ h₁.aemeasurable, lintegral_prod _ h₂.aemeasurable]
    congr 1
    refine lintegral_congr fun ξ ↦ ?_
    exact (hrate (displaced α i x ξ) x).trans
      ((min_comm _ _).trans (hrate x (displaced α i x ξ)).symm)
  have hwx : ∀ x, Measurable fun u : (Fin D → ℝ) × ℝ ↦
      w' (x, displaced α i x u.1, u.2) * B.indicator 1 x := fun x ↦
    (hwm'.comp (ht.comp measurable_prodMk_left)).mul_const _
  have hsplit : ∀ x, e x * moveNumbers D {u | move V kT α i x u ∈ B} =
      ∫⁻ u, w (x, displaced α i x u.1, u.2) * B.indicator 1 (displaced α i x u.1) ∂moveNumbers D +
      ∫⁻ u, w' (x, displaced α i x u.1, u.2) * B.indicator 1 x ∂moveNumbers D := by
    intro x
    have hm : MeasurableSet {u : (Fin D → ℝ) × ℝ | move V kT α i x u ∈ B} :=
      (measurable_move hV kT α i).comp measurable_prodMk_left hB
    rw [← lintegral_add_right _ (hwx x),
      ← lintegral_indicator_one hm, ← lintegral_const_mul _ (measurable_one.indicator hm)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : (x, displaced α i x u.1, u.2) ∈ 𝒜
    · have hu' : move V kT α i x u = displaced α i x u.1 := ite_eq_left hu
      simp [hw, hw', hu, hu', Set.indicator_apply]
    · have hu' : move V kT α i x u = x := ite_eq_right hu
      simp [hw, hw', hu, hu', Set.indicator_apply]
  have hadd (x) : ∫⁻ u, w (x, displaced α i x u.1, u.2) * B.indicator 1 x ∂moveNumbers D +
      ∫⁻ u, w' (x, displaced α i x u.1, u.2) * B.indicator 1 x ∂moveNumbers D =
      B.indicator e x := by
    rw [← lintegral_add_right _ (hwx x)]
    have : ∀ u : (Fin D → ℝ) × ℝ, w (x, displaced α i x u.1, u.2) * B.indicator 1 x +
        w' (x, displaced α i x u.1, u.2) * B.indicator 1 x = B.indicator e x := fun u ↦ by
      rw [← add_mul]
      by_cases hu : (x, displaced α i x u.1, u.2) ∈ 𝒜 <;>
        by_cases hx : x ∈ B <;> simp [hw, hw', hu, hx]
    simp [this]
  have hint : Measurable fun x ↦ ∫⁻ u, w' (x, displaced α i x u.1, u.2) * B.indicator 1 x
      ∂moveNumbers D :=
    ((hwm'.comp ht).mul (hBm.comp measurable_fst)).lintegral_prod_right'
  rw [lintegral_congr hsplit, lintegral_add_right _ hint, hswap, ← lintegral_add_right _ hint,
    lintegral_congr hadd, lintegral_indicator hB]

omit [Fact (0 < L)] in
/-- A move has a positive probability to carry the configuration `z` into an open set that a
displacement of the particle reaches from `z`. -/
private theorem moveNumbers_move_pos {V : ℝ → ℝ} (hV : Measurable V) (kT α : ℝ) (i : Fin N)
    (z : Configuration D N L) {ξ : Fin D → ℝ} (hξ : ∀ k, ξ k ∈ Set.Ioo (-1 : ℝ) 1)
    {U : Set (Configuration D N L)} (hU : IsOpen U) (hz : displaced α i z ξ ∈ U) :
    0 < moveNumbers D {u | move V kT α i z u ∈ U} := by
  have hd : Continuous fun ξ : Fin D → ℝ ↦ displaced α i z ξ :=
    (continuous_displaced α i).comp (Continuous.prodMk_right z)
  -- The displacements that lead into `U` have a positive probability.
  have hO : 0 < (Measure.pi fun _ : Fin D ↦ volume[|Set.Ioo (-1 : ℝ) 1])
      {ξ | displaced α i z ξ ∈ U} := by
    obtain ⟨t, ht, htU⟩ := isOpen_pi_iff'.1 (hU.preimage hd) ξ hz
    refine lt_of_lt_of_le ?_ (measure_mono htU)
    rw [Measure.pi_pi, CanonicallyOrderedAdd.prod_pos]
    intro k _
    rw [cond_apply measurableSet_Ioo]
    exact ENNReal.mul_pos (by simp)
      ((isOpen_Ioo.inter (ht k).1).measure_pos volume ⟨ξ k, hξ k, (ht k).2⟩).ne'
  rw [pos_iff_ne_zero]
  intro h₀
  have hm : MeasurableSet {u : (Fin D → ℝ) × ℝ | move V kT α i z u ∈ U} :=
    (measurable_move hV kT α i).comp measurable_prodMk_left hU.measurableSet
  rw [moveNumbers, Measure.measure_prod_null hm] at h₀
  -- For each of them the numbers that allow the move have a positive probability.
  obtain ⟨ξ', hξ', h₁⟩ := ((frequently_ae_mem_iff.2 hO.ne').and_eventually h₀).exists
  set q := min 1 (Real.exp (-(energy V (displaced α i z ξ') - energy V z) / kT)) with hq
  have hq₀ : 0 < q := lt_min one_pos (Real.exp_pos _)
  have h₂ : Set.Iio q ⊆ Prod.mk ξ' ⁻¹' {u : (Fin D → ℝ) × ℝ | move V kT α i z u ∈ U} := by
    intro η hη
    have : move V kT α i z (ξ', η) = displaced α i z ξ' :=
      ite_eq_left (Or.inr (hη.trans_le (min_le_right _ _)))
    rw [Set.mem_preimage, Set.mem_ofPred_eq, this]
    exact hξ'
  have h₃ := measure_mono_null h₂ h₁
  rw [unif_Iio (min_le_left _ _), ENNReal.ofReal_eq_zero] at h₃
  exact absurd hq₀ (not_lt.2 h₃)

omit [Fact (0 < L)] in
/-- The configurations after the moves are the trajectory of the iterated random maps `move`. -/
theorem run_eq_trajectory [NeZero N] (V : ℝ → ℝ) (kT α : ℝ) (x₀ : Configuration D N L)
    (u : ℕ → (Fin D → ℝ) × ℝ) (n : ℕ) :
    run V kT α x₀ u n = RandomMaps.trajectory (fun m ↦ move V kT α (Fin.ofNat N m)) x₀ u n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, ih, RandomMaps.trajectory]

omit [Fact (0 < L)] in
/-- The configurations near the end of a path of displacements have a positive probability. -/
private theorem randomNumbers_path_pos [NeZero N] {V : ℝ → ℝ} (hV : Measurable V) (kT α : ℝ)
    {ξ : ℕ → Fin D → ℝ} (hξ : ∀ m k, ξ m k ∈ Set.Ioo (-1 : ℝ) 1) {y : ℕ → Configuration D N L}
    (hy : ∀ m, y (m + 1) = displaced α (Fin.ofNat N m) (y m) (ξ m)) (n : ℕ)
    {U : Set (Configuration D N L)} (hU : IsOpen U) (hyU : y n ∈ U) :
    0 < randomNumbers D {u | run V kT α (y 0) u n ∈ U} := by
  simp only [run_eq_trajectory]
  have hf : ∀ m, Measurable fun z : Configuration D N L × ((Fin D → ℝ) × ℝ) ↦
      move V kT α (Fin.ofNat N m) z.1 z.2 := fun m ↦ measurable_move hV kT α _
  have ht : ∀ m, Measurable fun u : ℕ → (Fin D → ℝ) × ℝ ↦
      RandomMaps.trajectory (fun m ↦ move V kT α (Fin.ofNat N m)) (y 0) u m := fun m ↦
    (RandomMaps.measurable_trajectory hf m).comp measurable_prodMk_left
  induction n generalizing U with
  | zero => simp [RandomMaps.trajectory, randomNumbers, hyU]
  | succ n ih =>
    have hW : IsOpen {z : Configuration D N L | displaced α (Fin.ofNat N n) z (ξ n) ∈ U} :=
      hU.preimage ((continuous_displaced α _).comp (Continuous.prodMk_left (ξ n)))
    have h₁ := ih hW (by rwa [Set.mem_ofPred_eq, ← hy])
    -- The random numbers before the step `n` and those from the step `n` on are independent.
    have hglue := RandomMaps.measurePreserving_glue (moveNumbers D) n
    have hm : MeasurableSet {u : ℕ → (Fin D → ℝ) × ℝ |
        RandomMaps.trajectory (fun m ↦ move V kT α (Fin.ofNat N m)) (y 0) u (n + 1) ∈ U} :=
      ht (n + 1) hU.measurableSet
    rw [randomNumbers, ← hglue.measure_preimage hm.nullMeasurableSet, pos_iff_ne_zero]
    intro h₀
    rw [Measure.measure_prod_null (hglue.measurable hm)] at h₀
    obtain ⟨v, hv, h₂⟩ := ((frequently_ae_mem_iff.2 h₁.ne').and_eventually h₀).exists
    refine (moveNumbers_move_pos hV kT α (Fin.ofNat N n) _ (hξ n) hU hv).ne' ?_
    have hm' : MeasurableSet {u | move V kT α (Fin.ofNat N n) (RandomMaps.trajectory
        (fun m ↦ move V kT α (Fin.ofNat N m)) (y 0) v n) u ∈ U} :=
      (hf n).comp measurable_prodMk_left hU.measurableSet
    rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ moveNumbers D) 0).measure_preimage
      hm'.nullMeasurableSet]
    refine Eq.trans (congrArg _ ?_) h₂
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, RandomMaps.trajectory_glue_add]
    rfl

/-- The number of moves of the particle `i` among the first `n` moves. -/
private def moves [NeZero N] (i : Fin N) (n : ℕ) : ℕ := Nat.count (fun m ↦ Fin.ofNat N m = i) n

omit [Fact (0 < L)] in
private theorem moves_succ [NeZero N] (i : Fin N) (n : ℕ) :
    moves i (n + 1) = moves i n + if Fin.ofNat N n = i then 1 else 0 := Nat.count_succ _ _

omit [Fact (0 < L)] in
private theorem moves_eq [NeZero N] (i : Fin N) (n : ℕ) :
    moves i n = n / N + if i % N < n % N then 1 else 0 := by
  rw [← Nat.count_modEq_card _ (NeZero.pos N), moves]
  congr 1
  ext m
  simp [Fin.ext_iff, Nat.ModEq, Nat.mod_eq_of_lt i.isLt]

variable [NeZero N]

/-- **Any point can be reached** (`II:reach`), p. 7: a large enough number of moves takes the
particles from any configuration into any open set of configurations, with a positive probability,
when the energy is finite. For rigid spheres see `rigid_not_ergodic`. -/
theorem reach {V : ℝ → ℝ} (hV : Measurable V) (kT : ℝ) {α : ℝ} (hα : 0 < α) :
    ∃ n₀, ∀ n ≥ n₀, ∀ (x₀ : Configuration D N L) (U : Set (Configuration D N L)),
      IsOpen U → U.Nonempty → 0 < randomNumbers D {u | run V kT α x₀ u n ∈ U} := by
  have hL : 0 < L := Fact.out
  obtain ⟨K, hK⟩ := exists_nat_gt (L / α)
  have hK' : L < α * K := by rwa [div_lt_iff₀' hα] at hK
  refine ⟨N * K, fun n hn x₀ U hU ⟨y, hy⟩ ↦ ?_⟩
  -- The coordinates of the total displacements.
  have hd : ∀ j k, ∃ d : ℝ, (d : AddCircle L) = y j k - x₀ j k ∧ 0 ≤ d ∧ d < L := fun j k ↦ by
    have h := (AddCircle.equivIco L 0 (y j k - x₀ j k)).2
    exact ⟨_, AddCircle.coe_equivIco, h.1, by simpa using h.2⟩
  choose d hd₁ hd₂ hd₃ using hd
  -- Every particle makes its displacement in equal parts.
  have hc : ∀ j : Fin N, (K : ℝ) ≤ moves j n := fun j ↦ by
    rw [moves_eq]
    have : K ≤ n / N := (Nat.le_div_iff_mul_le (NeZero.pos N)).2 (by rwa [mul_comm])
    exact_mod_cast this.trans (Nat.le_add_right _ _)
  have hK₀ : (0 : ℝ) < K := by
    by_contra h
    have : (K : ℝ) = 0 := le_antisymm (not_lt.1 h) K.cast_nonneg
    rw [this, mul_zero] at hK'
    linarith
  let ξ : ℕ → Fin D → ℝ := fun m k ↦ d (Fin.ofNat N m) k / (α * moves (Fin.ofNat N m) n)
  let z : ℕ → Configuration D N L := fun m j k ↦
    x₀ j k + ((moves j m * (d j k / moves j n) : ℝ) : AddCircle L)
  have hξ : ∀ m k, ξ m k ∈ Set.Ioo (-1 : ℝ) 1 := fun m k ↦ by
    have h₁ : 0 < α * moves (Fin.ofNat N m) n := mul_pos hα (hK₀.trans_le (hc _))
    refine ⟨lt_of_lt_of_le (by norm_num) (div_nonneg (hd₂ _ _) h₁.le), (div_lt_one h₁).2 ?_⟩
    exact (hd₃ _ _).trans (hK'.trans_le (mul_le_mul_of_nonneg_left (hc _) hα.le))
  have hz : ∀ m, z (m + 1) = displaced α (Fin.ofNat N m) (z m) (ξ m) := fun m ↦ by
    ext j k
    rcases eq_or_ne j (Fin.ofNat N m) with rfl | hj
    · rw [displaced, Function.update_self]
      simp only [z, ξ, moves_succ, ite_true]
      rw [add_assoc, ← AddCircle.coe_add]
      congr 2
      have := (hK₀.trans_le (hc (Fin.ofNat N m))).ne'
      push_cast
      field_simp
    · rw [displaced, Function.update_of_ne hj]
      simp only [z, moves_succ, hj.symm, ite_false, add_zero]
  have hz₀ : z 0 = x₀ := by
    ext j k
    simp [z, moves]
  have hzn : z n = y := by
    ext j k
    have := (hK₀.trans_le (hc j)).ne'
    simp only [z]
    rw [mul_div_cancel₀ _ this, hd₁, add_sub_cancel]
  rw [← hz₀]
  exact randomNumbers_path_pos hV kT α hξ hz n hU (hzn ▸ hy)

omit [Fact (0 < L)] in
/-- **Small steps** (`II:small-steps`), p. 8: if the maximum displacement `α` is too small, the
system moves slowly. In `n` moves a coordinate of a particle changes by at most `α (n / N + 1)`. -/
theorem small_steps (V : ℝ → ℝ) (kT : ℝ) {α : ℝ} (hα : 0 ≤ α) (x₀ : Configuration D N L)
    {u : ℕ → (Fin D → ℝ) × ℝ} (hu : ∀ m k, |(u m).1 k| ≤ 1) (n : ℕ) (i : Fin N) (k : Fin D) :
    ‖run V kT α x₀ u n i k - x₀ i k‖ ≤ α * (n / N + 1) := by
  have h : ∀ n, ‖run V kT α x₀ u n i k - x₀ i k‖ ≤ α * moves i n := by
    intro n
    induction n with
    | zero => simp [run, moves]
    | succ n ih =>
      have hstep : ‖run V kT α x₀ u (n + 1) i k - run V kT α x₀ u n i k‖ ≤
          α * (if Fin.ofNat N n = i then 1 else 0) := by
        rw [run, move]
        split_ifs with h₁ h₂ h₂
        · subst h₂
          rw [displaced, Function.update_self, add_sub_cancel_left, mul_one]
          exact norm_coe_mul_le hα (hu n k)
        · rw [displaced, Function.update_of_ne (Ne.symm h₂)]
          simp
        · simpa using hα
        · simp
      calc _ = ‖(run V kT α x₀ u (n + 1) i k - run V kT α x₀ u n i k) +
            (run V kT α x₀ u n i k - x₀ i k)‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ α * (if Fin.ofNat N n = i then 1 else 0) + α * moves i n := add_le_add hstep ih
        _ = _ := by rw [moves_succ]; push_cast; ring
  refine (h n).trans (mul_le_mul_of_nonneg_left ?_ hα)
  rw [moves_eq]
  push_cast
  have h₁ : ((n / N : ℕ) : ℝ) ≤ n / N := Nat.cast_div_le
  split_ifs <;> linarith

omit [NeZero N] in
/-- **Large steps** (`II:large-steps`), p. 8: if the maximum displacement `α` is too large, most
moves will be forbidden. For rigid spheres and `2 α ≤ L` the probability that a move of the particle
`i` is allowed is at most the volume of the positions where it does not overlap the others, divided
by the volume of the cube of side `2 α`. -/
theorem large_steps (d₀ : ℝ) {α : ℝ} (hα : 0 < α) (hαL : 2 * α ≤ L) (x : Configuration D N L)
    (i : Fin N) :
    (moveNumbers D).real {u | NoOverlap d₀ (displaced α i x u.1)} ≤
      volume.real {y : Fin D → AddCircle L | NoOverlap d₀ (Function.update x i y)} /
        (2 * α) ^ D := by
  -- The coordinates of the particle as real numbers.
  choose X hX using fun k ↦ QuotientAddGroup.mk_surjective (x i k)
  set S := {y : Fin D → AddCircle L | NoOverlap d₀ (Function.update x i y)}
  set T : Set (Fin D → ℝ) := (fun s k ↦ (s k : AddCircle L)) ⁻¹' S with hT
  have hset : {u : (Fin D → ℝ) × ℝ | NoOverlap d₀ (displaced α i x u.1)} =
      (fun u k ↦ X k + α * u.1 k) ⁻¹' T := by
    ext u
    have : (fun k ↦ x i k + ((α * u.1 k : ℝ) : AddCircle L)) =
        fun k ↦ ((X k + α * u.1 k : ℝ) : AddCircle L) := by
      funext k
      rw [AddCircle.coe_add, ← hX k]
    simp only [hT, S, displaced, this, Set.mem_ofPred_eq, Set.mem_preimage]
  -- A cube of side at most `L` covers no point of the torus twice.
  have hbox : volume ((Set.univ.pi fun k ↦ Set.Ioo (X k - α) (X k + α)) ∩ T) ≤ volume S := by
    have h := measurePreserving_pi
      (fun k ↦ volume.restrict (Set.Ioc (X k - α) (X k - α + L))) (fun _ ↦ volume)
      (fun k ↦ AddCircle.measurePreserving_mk L (X k - α))
    rw [← Measure.restrict_pi_pi] at h
    calc _ ≤ volume (T ∩ Set.univ.pi fun k ↦ Set.Ioc (X k - α) (X k - α + L)) := by
          rw [Set.inter_comm]
          gcongr with k
          exact fun t ht ↦ ⟨ht.1, ht.2.le.trans (by linarith)⟩
      _ ≤ (volume.restrict (Set.univ.pi fun k ↦ Set.Ioc (X k - α) (X k - α + L))) T :=
          Measure.le_restrict_apply _ _
      _ ≤ _ := Measure.le_map_apply h.aemeasurable S
      _ = volume S := by rw [h.map_eq]; rfl
  have hmain : moveNumbers D {u | NoOverlap d₀ (displaced α i x u.1)} ≤
      (ENNReal.ofReal (2 * α) ^ D)⁻¹ * volume S := by
    rw [hset]
    refine (Measure.le_map_apply (by fun_prop) T).trans ?_
    rw [equation3 hα X, cond_apply (.univ_pi fun k ↦ measurableSet_Ioo), volume_pi_pi]
    have (k : Fin D) : volume (Set.Ioo (X k - α) (X k + α)) = ENNReal.ofReal (2 * α) := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
  rw [measureReal_def, measureReal_def, div_eq_inv_mul]
  refine (ENNReal.toReal_mono ?_ hmain).trans_eq ?_
  · exact ENNReal.mul_ne_top (by simp [hα]) (measure_ne_top _ _)
  · rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity)]

end Metropolis1953
