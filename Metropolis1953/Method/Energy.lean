module

public import Metropolis1953.Defs
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Section II: the energy and the canonical average

The minimum distance and its images (p. 3), the energy (1) and its symmetry, and the canonical average
(2), from which the momenta separate off (p. 4). -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory

section Images

variable {D : ℕ} {L : ℝ}

/-- The distance between the point `a` and the image of the point `b` in the square with the index `n`,
an integer for each coordinate. -/
noncomputable def imageDist (L : ℝ) (a b : Fin D → ℝ) (n : Fin D → ℤ) : ℝ :=
  √(∑ k, (a k - (b k + n k * L)) ^ 2)

/-- In each coordinate the norm on the circle of length `L` is the least absolute value over the
representatives. -/
private lemma norm_coe_le_abs_sub (t : ℝ) (n : ℤ) : ‖(t : AddCircle L)‖ ≤ |t - n * L| := by
  have h : ((t - n * L : ℝ) : AddCircle L) = t := by
    rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
      sub_zero]
  rw [← h]
  exact QuotientAddGroup.norm_mk_le_norm

/-- **The minimum distance** (`II:minimum-distance`), p. 3: the shortest distance between a particle `A`
and any of the particles `B`, of which there is one in each of the squares. It is attained. -/
theorem isLeast_minDist (hL : 0 < L) (a b : Fin D → ℝ) :
    IsLeast (Set.range (imageDist L a b))
      (minDist (fun k ↦ (a k : AddCircle L)) (fun k ↦ (b k : AddCircle L))) := by
  constructor
  · refine ⟨fun k ↦ round (L⁻¹ * (a k - b k)), ?_⟩
    simp only [imageDist, minDist, ← AddCircle.coe_sub, AddCircle.norm_eq, sq_abs, sub_sub]
  · rintro _ ⟨n, rfl⟩
    simp only [imageDist, minDist, ← AddCircle.coe_sub]
    refine Real.sqrt_le_sqrt (sum_le_sum fun k _ ↦ ?_)
    rw [← sq_abs (a k - _), ← sub_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_coe_le_abs_sub _ _) 2

private lemma abs_coord_le_imageDist (a b : Fin D → ℝ) (n : Fin D → ℤ) (k : Fin D) :
    |a k - (b k + n k * L)| ≤ imageDist L a b n := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (single_le_sum (f := fun k ↦ (a k - (b k + n k * L)) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ k))

/-- **Only one image counts** (`II:one-image`), pp. 3 and 4: at most one of the images of `B` is at a
distance less than `L / 2` from `A`. -/
theorem image_unique (hL : 0 < L) (a b : Fin D → ℝ) {n n' : Fin D → ℤ}
    (hn : imageDist L a b n < L / 2) (hn' : imageDist L a b n' < L / 2) : n = n' := by
  funext k
  have h := abs_lt.mp ((abs_coord_le_imageDist a b n k).trans_lt hn)
  have h' := abs_lt.mp ((abs_coord_le_imageDist a b n' k).trans_lt hn')
  have h₁ : ((n k - n' k : ℤ) : ℝ) < 1 := by
    push_cast
    exact lt_of_mul_lt_mul_right (by linarith [h.1, h'.2]) hL.le
  have h₂ : (-1 : ℝ) < (n k - n' k : ℤ) := by
    push_cast
    exact lt_of_mul_lt_mul_right (by linarith [h.2, h'.1]) hL.le
  have h₁' : n k - n' k < 1 := by exact_mod_cast h₁
  have h₂' : -1 < n k - n' k := by exact_mod_cast h₂
  omega

/-- For a potential that vanishes from the distance `L / 2` on, the sum over all images of `B` is the
potential at the minimum distance (`II:one-image`). -/
theorem tsum_image_eq (hL : 0 < L) {V : ℝ → ℝ} (hV : ∀ r, L / 2 ≤ r → V r = 0) (a b : Fin D → ℝ) :
    ∑' n, V (imageDist L a b n) =
      V (minDist (fun k ↦ (a k : AddCircle L)) (fun k ↦ (b k : AddCircle L))) := by
  obtain ⟨⟨n₀, hn₀⟩, hmin⟩ := isLeast_minDist hL a b
  rw [← hn₀]
  refine tsum_eq_single n₀ fun n hn ↦ hV _ (not_lt.mp fun h ↦ hn ?_)
  refine image_unique hL a b h (lt_of_le_of_lt ?_ h)
  rw [hn₀]
  exact hmin ⟨n, rfl⟩

end Images

section Canonical

variable {D N : ℕ} {L : ℝ}

/-- **Interchange of particles** (`II:interchange`), footnote of p. 7: the energy does not change when
the particles are interchanged. -/
theorem energy_comp_perm (V : ℝ → ℝ) (x : Configuration D N L) (σ : Equiv.Perm (Fin N)) :
    energy V (x ∘ σ) = energy V x := by
  simp only [energy, sum_filter, Function.comp_apply]
  congr 1
  rw [← Equiv.sum_comp σ (fun i ↦ ∑ j, if j ≠ i then V (minDist (x i) (x j)) else 0)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp σ (fun j ↦ if j ≠ σ i then V (minDist (x (σ i)) (x j)) else 0)]
  simp only [ne_eq, σ.injective.eq_iff]

/-- The interchange of particles preserves the volume of the configurations. -/
private lemma integral_comp_perm [Fact (0 < L)] (G : Configuration D N L → ℝ)
    (σ : Equiv.Perm (Fin N)) : ∫ x : Configuration D N L, G (x ∘ σ) = ∫ x, G x := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ Fin D → AddCircle L) σ.symm
  rw [← h.integral_comp' G]
  refine integral_congr_ae (.of_forall fun x ↦ congrArg G ?_)
  funext i
  have := Equiv.piCongrLeft_apply_apply (fun _ : Fin N ↦ Fin D → AddCircle L) σ.symm x (σ i)
  simpa [MeasurableEquiv.coe_piCongrLeft] using this.symm

/-- The canonical average does not change when the particles are interchanged (`II:interchange`). -/
theorem canonicalAverage_comp_perm [Fact (0 < L)] (V : ℝ → ℝ) (kT : ℝ) (F : Configuration D N L → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    canonicalAverage V kT (fun x ↦ F (x ∘ σ)) = canonicalAverage V kT F := by
  have h := integral_comp_perm (fun x ↦ F x * Real.exp (-energy V x / kT)) σ
  simp only [energy_comp_perm] at h
  rw [canonicalAverage, canonicalAverage, h]

/-- The total energy of `N` particles of mass `m` with the momenta `p` and the positions `q`. -/
noncomputable def totalEnergy (V : ℝ → ℝ) (m : ℝ) (p : Fin N → Fin D → ℝ) (q : Configuration D N L) : ℝ :=
  (∑ i, ∑ k, p i k ^ 2) / (2 * m) + energy V q

/-- The weight of the canonical ensemble is the product of a factor for the momenta and a factor for
the positions. -/
theorem exp_totalEnergy (V : ℝ → ℝ) (m kT : ℝ) (p : Fin N → Fin D → ℝ) (q : Configuration D N L) :
    Real.exp (-totalEnergy V m p q / kT) =
      Real.exp (-(∑ i, ∑ k, p i k ^ 2) / (2 * m * kT)) * Real.exp (-energy V q / kT) := by
  rw [← Real.exp_add, totalEnergy, ← div_div]
  ring_nf

/-- The integral of the Gaussian weight of the momenta is positive. -/
theorem integral_exp_momenta_pos {c : ℝ} (hc : 0 < c) :
    0 < ∫ p : Fin N → Fin D → ℝ, Real.exp (-(∑ i, ∑ k, p i k ^ 2) / c) := by
  have h (p : Fin N → Fin D → ℝ) : Real.exp (-(∑ i, ∑ k, p i k ^ 2) / c) =
      ∏ i, ∏ k, Real.exp (-c⁻¹ * p i k ^ 2) := by
    simp only [← Real.exp_sum, ← mul_sum]
    ring_nf
  simp only [h]
  rw [integral_fintype_prod_volume_eq_prod (fun (_ : Fin N) (p : Fin D → ℝ) ↦
    ∏ k, Real.exp (-c⁻¹ * p k ^ 2))]
  refine prod_pos fun i _ ↦ ?_
  rw [integral_fintype_prod_volume_eq_prod (fun (_ : Fin D) (t : ℝ) ↦ Real.exp (-c⁻¹ * t ^ 2))]
  refine prod_pos fun k _ ↦ ?_
  rw [integral_gaussian]
  positivity

/-- **Equation (2)** (`eq:2`), p. 4: the canonical average over the phase space of a function of the
positions is the average over the configurations, since the integrals over the momenta separate off. -/
theorem canonicalAverage_eq_phaseSpace [Fact (0 < L)] (V : ℝ → ℝ) {kT m : ℝ} (hkT : 0 < kT) (hm : 0 < m)
    (F : Configuration D N L → ℝ) :
    (∫ z : (Fin N → Fin D → ℝ) × Configuration D N L,
        F z.2 * Real.exp (-totalEnergy V m z.1 z.2 / kT)) /
      (∫ z : (Fin N → Fin D → ℝ) × Configuration D N L, Real.exp (-totalEnergy V m z.1 z.2 / kT)) =
      canonicalAverage V kT F := by
  have h := integral_exp_momenta_pos (N := N) (D := D) (c := 2 * m * kT) (by positivity)
  simp only [exp_totalEnergy, mul_left_comm (F _)]
  rw [Measure.volume_eq_prod,
    integral_prod_mul (fun p : Fin N → Fin D → ℝ ↦ Real.exp (-(∑ i, ∑ k, p i k ^ 2) / (2 * m * kT)))
      (fun q : Configuration D N L ↦ F q * Real.exp (-energy V q / kT)),
    integral_prod_mul (fun p : Fin N → Fin D → ℝ ↦ Real.exp (-(∑ i, ∑ k, p i k ^ 2) / (2 * m * kT)))
      (fun q : Configuration D N L ↦ Real.exp (-energy V q / kT)),
    mul_div_mul_left _ _ h.ne', canonicalAverage]

end Canonical

end Metropolis1953
