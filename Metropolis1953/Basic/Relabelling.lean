module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Positions relative to one of the points

Of `n + 1` points of a space, one is at the origin and the others have the positions `y`. After a
permutation of the points, the positions relative to the new first point are a linear function of
`y`, and this function preserves the volume: it has a finite order, so that its determinant is `1`
or `-1`. -/

@[expose] public section

namespace RelativePositions

open MeasureTheory

variable {n : ℕ} {E : Type*} [AddCommGroup E]

/-- The positions of the points `0, …, n`, with the point `0` at the origin. -/
def positions (y : Fin n → E) : Fin (n + 1) → E := Fin.cons 0 y

@[simp] theorem positions_zero (y : Fin n → E) : positions y 0 = 0 := rfl

@[simp] theorem positions_succ (y : Fin n → E) (i : Fin n) : positions y i.succ = y i := rfl

theorem positions_add (y z : Fin n → E) : positions (y + z) = positions y + positions z := by
  ext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

variable [Module ℝ E]

theorem positions_smul (c : ℝ) (y : Fin n → E) : positions (c • y) = c • positions y := by
  ext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

/-- The positions relative to the point `σ 0`, after the permutation `σ` of the points. -/
def relabel (σ : Equiv.Perm (Fin (n + 1))) : (Fin n → E) →ₗ[ℝ] (Fin n → E) where
  toFun y i := positions y (σ i.succ) - positions y (σ 0)
  map_add' y z := by
    ext i
    simp only [positions_add, Pi.add_apply]
    abel
  map_smul' c y := by
    ext i
    simp only [positions_smul, Pi.smul_apply, RingHom.id_apply, smul_sub]

theorem positions_relabel (σ : Equiv.Perm (Fin (n + 1))) (y : Fin n → E) (i : Fin (n + 1)) :
    positions (relabel σ y) i = positions y (σ i) - positions y (σ 0) := by
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp
  · rfl

private theorem relabel_mul (σ τ : Equiv.Perm (Fin (n + 1))) :
    (relabel (σ * τ) : (Fin n → E) →ₗ[ℝ] _) = relabel τ ∘ₗ relabel σ := by
  refine LinearMap.ext fun y ↦ funext fun i ↦ ?_
  change positions y ((σ * τ) i.succ) - positions y ((σ * τ) 0) =
    positions (relabel σ y) (τ i.succ) - positions (relabel σ y) (τ 0)
  rw [positions_relabel, positions_relabel, sub_sub_sub_cancel_right]
  rfl

private theorem relabel_pow (σ : Equiv.Perm (Fin (n + 1))) (m : ℕ) :
    (relabel (σ ^ m) : (Fin n → E) →ₗ[ℝ] _) = relabel σ ^ m := by
  induction m with
  | zero =>
    refine LinearMap.ext fun y ↦ funext fun i ↦ ?_
    change positions y i.succ - positions y 0 = y i
    simp
  | succ m ih => rw [pow_succ, relabel_mul, ih, pow_succ']; rfl

private theorem abs_det_relabel (σ : Equiv.Perm (Fin (n + 1))) :
    |LinearMap.det (relabel σ : (Fin n → E) →ₗ[ℝ] _)| = 1 := by
  have h : (relabel σ : (Fin n → E) →ₗ[ℝ] _) ^ orderOf σ = 1 := by
    rw [← relabel_pow, pow_orderOf_eq_one, ← pow_zero σ, relabel_pow, pow_zero]
  have h' := congrArg (fun f ↦ |LinearMap.det f|) h
  simp only [map_pow, map_one, abs_pow, abs_one] at h'
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (orderOf_pos σ).ne').mp h'

/-- The change to the positions relative to another point preserves the volume. -/
theorem volume_preimage_relabel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [SigmaFinite (volume : Measure E)]
    [(volume : Measure E).IsAddHaarMeasure] (σ : Equiv.Perm (Fin (n + 1))) (S : Set (Fin n → E)) :
    volume (relabel σ ⁻¹' S) = volume S := by
  have hdet := abs_det_relabel (E := E) σ
  have h0 : LinearMap.det (relabel σ : (Fin n → E) →ₗ[ℝ] _) ≠ 0 := by
    intro h
    simp [h] at hdet
  have : (volume : Measure (Fin n → E)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  rw [Measure.addHaar_preimage_linearMap volume h0, abs_inv, hdet]
  simp

end RelativePositions
