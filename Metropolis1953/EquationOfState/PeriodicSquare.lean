module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Metropolis1953.Defs

/-! # Configurations in the periodic square

The integrals over the square `[0, L)²` are integrals over the periodic square, the distance between
two particles has no value with a positive probability, and the canonical averages of the numbers of
pairs are sums of volumes.
-/

@[expose] public section

namespace Metropolis1953.PeriodicSquare

open Finset MeasureTheory Filter Topology

section Instances

variable {N : ℕ} {L : ℝ} [Fact (0 < L)]

instance : BorelSpace (Fin 2 → AddCircle L) := inferInstance

instance : SecondCountableTopology (Fin 2 → AddCircle L) := inferInstance

instance : BorelSpace (Configuration 2 N L) := Pi.borelSpace

instance : SecondCountableTopology (Configuration 2 N L) := inferInstance

instance : (volume : Measure (Configuration 2 N L)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure _

instance :
    (volume : Measure ((Fin 2 → AddCircle L) × (Fin 2 → AddCircle L))).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

instance :
    (volume : Measure (Configuration 2 N L × (Fin 2 → AddCircle L))).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

instance : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := ⟨by simp⟩

end Instances

/-- The configuration in the periodic square of a point of `ℝ^{2N}`. -/
def wrap {N : ℕ} (L : ℝ) (x : Fin N → Fin 2 → ℝ) : Configuration 2 N L :=
  fun i k ↦ (x i k : AddCircle L)

/-- The distance between two particles depends continuously on their positions. -/
@[fun_prop]
theorem continuous_minDist {D : ℕ} {L : ℝ} {X : Type*} [TopologicalSpace X]
    {f g : X → Fin D → AddCircle L} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ minDist (f x) (g x) := by
  unfold minDist
  fun_prop

/-- The distance between two particles is symmetric. -/
theorem minDist_comm {D : ℕ} {L : ℝ} (a b : Fin D → AddCircle L) : minDist a b = minDist b a := by
  simp only [minDist, norm_sub_rev]

/-- The distance between two particles is nonnegative. -/
theorem minDist_nonneg {D : ℕ} {L : ℝ} (a b : Fin D → AddCircle L) : 0 ≤ minDist a b :=
  Real.sqrt_nonneg _

/-- The configurations without overlap are a measurable set. -/
theorem measurableSet_noOverlap {D N : ℕ} {L : ℝ} [Fact (0 < L)] (d₀ : ℝ) :
    MeasurableSet {x : Configuration D N L | NoOverlap d₀ x} := by
  simp only [NoOverlap, Set.ofPred_forall]
  refine .iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦ ?_
  exact (isClosed_le continuous_const (by fun_prop)).measurableSet

/-- The map from the square `[0, L)²` to the periodic square preserves the volume of the
configurations. -/
theorem measurePreserving_wrap {N : ℕ} {L : ℝ} [hL : Fact (0 < L)] :
    MeasurePreserving (wrap (N := N) L)
      (volume.restrict (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Ico 0 L)) volume := by
  have h1 : MeasurePreserving (β := AddCircle L) ((↑) : ℝ → AddCircle L)
      (volume.restrict (Set.Ico 0 L)) := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    simpa using AddCircle.measurePreserving_mk L 0
  rw [volume_pi, volume_pi, Measure.restrict_pi_pi]
  simp only [volume_pi]
  simp only [Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_pi _ _ fun _ ↦ h1

/-- The allowed region is the part of the cube over the configurations without overlap. -/
theorem allowedRegion_eq {N : ℕ} (d₀ L : ℝ) : allowedRegion N d₀ L =
    wrap L ⁻¹' {x | NoOverlap d₀ x} ∩ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Ico 0 L := by
  ext x
  simp only [allowedRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi,
    Set.mem_univ, true_imp_iff]
  exact and_comm

/-- An integral over the configurations in the square `[0, L)²` without overlap is an integral over
those of the periodic square. -/
theorem setIntegral_allowedRegion {N : ℕ} {L : ℝ} [Fact (0 < L)] (d₀ : ℝ)
    {F : Configuration 2 N L → ℝ} (hF : Measurable F) :
    ∫ x in allowedRegion N d₀ L, F (wrap L x) = ∫ x in {x | NoOverlap d₀ x}, F x := by
  have h := measurePreserving_wrap (N := N) (L := L)
  have h' := h.restrict_preimage (measurableSet_noOverlap d₀)
  rw [Measure.restrict_restrict (h.measurable (measurableSet_noOverlap d₀)),
    ← allowedRegion_eq] at h'
  rw [← h'.map_eq, integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]

/-- The configurations without overlap in the square `[0, L)²` have the volume of those of the
periodic square. -/
theorem volume_allowedRegion {N : ℕ} {L : ℝ} [Fact (0 < L)] (d₀ : ℝ) :
    volume.real (allowedRegion N d₀ L) =
      volume.real {x : Configuration 2 N L | NoOverlap d₀ x} := by
  simpa using setIntegral_allowedRegion (N := N) (L := L) d₀ (F := fun _ ↦ 1) measurable_const

/-! ### The distances in the periodic square -/

/-- The distance between two particles is a function of their relative position. -/
theorem minDist_eq_sub_zero {D : ℕ} {L : ℝ} (a b : Fin D → AddCircle L) :
    minDist a b = minDist (a - b) 0 := by
  simp [minDist]

/-- The map from the square `(-L/2, L/2]²` to the periodic square preserves the area. -/
theorem measurePreserving_mk_centered {L : ℝ} [hL : Fact (0 < L)] :
    MeasurePreserving (fun (x : Fin 2 → ℝ) k ↦ (x k : AddCircle L))
      (volume.restrict (Set.univ.pi fun _ ↦ Set.Ioc (-(L / 2)) (L / 2))) volume := by
  have h1 : MeasurePreserving (β := AddCircle L) ((↑) : ℝ → AddCircle L)
      (volume.restrict (Set.Ioc (-(L / 2)) (L / 2))) := by
    have := AddCircle.measurePreserving_mk L (-(L / 2))
    rwa [show -(L / 2) + L = L / 2 by ring] at this
  rw [volume_pi, volume_pi, Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ fun _ ↦ h1

/-- In the square `(-L/2, L/2]²` the distance to zero is the Euclidean norm. -/
theorem minDist_mk_zero {L : ℝ} [hL : Fact (0 < L)] {x : Fin 2 → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (-(L / 2)) (L / 2)) :
    minDist (fun k ↦ (x k : AddCircle L)) 0 = √(∑ k, x k ^ 2) := by
  have h : ∀ k, ‖(x k : AddCircle L)‖ = |x k| := by
    intro k
    rw [AddCircle.norm_coe_eq_abs_iff _ hL.out.ne', abs_of_pos hL.out, abs_le]
    exact ⟨(hx k trivial).1.le, (hx k trivial).2⟩
  simp [minDist, h]

/-- A circle in the plane is a null set. -/
theorem volume_circle (c : ℝ) : volume {x : Fin 2 → ℝ | √(∑ k, x k ^ 2) = c} = 0 := by
  have hm : MeasurableSet (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) c) :=
    Metric.isClosed_sphere.measurableSet
  have h := (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hm.nullMeasurableSet
  rw [Measure.addHaar_sphere] at h
  rw [← h]
  congr 1
  ext x
  simp [EuclideanSpace.norm_eq]

/-- A circle in the periodic square is a null set. -/
theorem volume_minDist_zero_eq {L : ℝ} [Fact (0 < L)] (c : ℝ) :
    volume {y : Fin 2 → AddCircle L | minDist y 0 = c} = 0 := by
  have hm : MeasurableSet {y : Fin 2 → AddCircle L | minDist y 0 = c} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [← measurePreserving_mk_centered.measure_preimage hm.nullMeasurableSet,
    Measure.restrict_apply (measurePreserving_mk_centered.measurable hm)]
  refine measure_mono_null ?_ (volume_circle c)
  rintro x ⟨h, hx⟩
  rwa [Set.mem_preimage, Set.mem_ofPred_eq, minDist_mk_zero hx] at h

/-- The configurations with a given distance between two particles are a null set. -/
theorem volume_minDist_eq {N : ℕ} {L : ℝ} [Fact (0 < L)] {i j : Fin N} (hij : i ≠ j) (c : ℝ) :
    volume {x : Configuration 2 N L | minDist (x i) (x j) = c} = 0 := by
  let f : Configuration 2 N L →+ (Fin 2 → AddCircle L) :=
    Pi.evalAddMonoidHom (fun _ ↦ Fin 2 → AddCircle L) i - Pi.evalAddMonoidHom _ j
  have hf : Continuous f := by
    change Continuous fun x : Configuration 2 N L ↦ x i - x j
    fun_prop
  have hs : Function.Surjective f := fun y ↦ ⟨Function.update 0 i y, by
    simp [f, hij.symm]⟩
  have := Measure.isAddHaarMeasure_map_of_isFiniteMeasure
    (volume : Measure (Configuration 2 N L)) f hf hs
  have hac : Measure.map f volume ≪ (volume : Measure (Fin 2 → AddCircle L)) :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have hm : MeasurableSet {y : Fin 2 → AddCircle L | minDist y 0 = c} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have h := hac (volume_minDist_zero_eq c)
  rw [Measure.map_apply hf.measurable hm] at h
  convert h using 2
  ext x
  change _ ↔ minDist (x i - x j) 0 = c
  rw [← minDist_eq_sub_zero]
  rfl

/-- A ring in the periodic square is a measurable set. -/
theorem measurableSet_ring {L : ℝ} [Fact (0 < L)] (a b : ℝ) :
    MeasurableSet {y : Fin 2 → AddCircle L | a ≤ minDist y 0 ∧ minDist y 0 < b} :=
  have h : Continuous fun y : Fin 2 → AddCircle L ↦ minDist y 0 := by fun_prop
  (isClosed_le continuous_const h).measurableSet.inter (isOpen_lt h continuous_const).measurableSet

/-! ### The numbers of the pairs -/

/-- The unordered pairs of different particles. -/
def pairs (N : ℕ) : Finset (Fin N × Fin N) := {p | p.1 < p.2}

/-- A pair is in `pairs N` if its first particle has the smaller number. -/
theorem mem_pairs {N : ℕ} {p : Fin N × Fin N} : p ∈ pairs N ↔ p.1 < p.2 := by simp [pairs]

/-- The ordered pairs of different particles with a symmetric property are twice as many as the
unordered ones. -/
theorem card_ne_eq_two_mul_card_lt {N : ℕ} (R : Fin N → Fin N → Prop) (hR : ∀ i j, R i j ↔ R j i)
    [DecidablePred fun p : Fin N × Fin N ↦ p.1 ≠ p.2 ∧ R p.1 p.2]
    [DecidablePred fun p : Fin N × Fin N ↦ R p.1 p.2] :
    #{p : Fin N × Fin N | p.1 ≠ p.2 ∧ R p.1 p.2} = 2 * #{p ∈ pairs N | R p.1 p.2} := by
  classical
  have h1 : ({p : Fin N × Fin N | p.1 ≠ p.2 ∧ R p.1 p.2} : Finset _) =
      {p ∈ pairs N | R p.1 p.2} ∪ ({p ∈ pairs N | R p.1 p.2} : Finset _).map
        (Equiv.prodComm _ _).toEmbedding := by
    ext ⟨i, j⟩
    simp only [pairs, mem_filter, mem_univ, true_and, mem_union, mem_map_equiv,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, hR j i, ← or_and_right,
      ne_iff_lt_or_gt]
  rw [h1, card_union_of_disjoint, card_map, two_mul]
  rw [disjoint_left]
  rintro ⟨i, j⟩ h h'
  simp only [pairs, mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk] at h h'
  exact h.1.asymm h'.1

open scoped Classical in
/-- The integral of the number of the pairs with a property is the sum over the pairs of the volumes
of the configurations with this property. -/
theorem setIntegral_card_pairs {N : ℕ} {L : ℝ} [Fact (0 < L)] (d₀ : ℝ) (s : Finset (Fin N × Fin N))
    {R : Fin N × Fin N → Configuration 2 N L → Prop} (hR : ∀ p, MeasurableSet {x | R p x}) :
    ∫ x in allowedRegion N d₀ L, (#{p ∈ s | R p (wrap L x)} : ℝ) =
      ∑ p ∈ s, volume.real {x : Configuration 2 N L | NoOverlap d₀ x ∧ R p x} := by
  have h : ∀ x, (#{p ∈ s | R p x} : ℝ) = ∑ p ∈ s, {x | R p x}.indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    simp [Set.indicator_apply]
  have hm : Measurable fun x : Configuration 2 N L ↦ (#{p ∈ s | R p x} : ℝ) := by
    simp only [h]
    exact Finset.measurable_sum _ fun p _ ↦ measurable_const.indicator (hR p)
  rw [setIntegral_allowedRegion d₀ hm]
  simp only [h]
  rw [integral_finsetSum _ fun p _ ↦ (integrable_const (1 : ℝ)).indicator (hR p)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [setIntegral_indicator (hR p)]
  simp
  rfl

/-- The density near the surface of a particle by the volumes of the configurations with a given
pair at a distance less than `d₀ + ε`. -/
theorem densityNearContact_eq (N : ℕ) {L : ℝ} [Fact (0 < L)] (d₀ ε : ℝ) :
    densityNearContact N d₀ L ε = 2 * (∑ p ∈ pairs N, volume.real {x : Configuration 2 N L |
      NoOverlap d₀ x ∧ minDist (x p.1) (x p.2) < d₀ + ε}) / configurationIntegral N d₀ L /
        (N * (Real.pi * (d₀ + ε) ^ 2 - Real.pi * d₀ ^ 2)) := by
  classical
  have hR : ∀ p : Fin N × Fin N,
      MeasurableSet {x : Configuration 2 N L | minDist (x p.1) (x p.2) < d₀ + ε} := fun p ↦
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  rw [densityNearContact, ← setIntegral_card_pairs d₀ _ hR, ← integral_const_mul (2 : ℝ)]
  refine congrArg₂ _ (congrArg₂ _ (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)) rfl) rfl
  have := congrArg (Nat.cast (R := ℝ)) (card_ne_eq_two_mul_card_lt
    (fun i j ↦ minDist (wrap L x i) (wrap L x j) < d₀ + ε) fun i j ↦ by rw [minDist_comm])
  rw [Nat.cast_mul, Nat.cast_ofNat] at this
  exact this

end Metropolis1953.PeriodicSquare
