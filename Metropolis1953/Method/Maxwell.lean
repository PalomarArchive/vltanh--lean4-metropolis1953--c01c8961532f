module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Metropolis1953.Method.Energy

/-! # Section III A: the velocities

For any potential that does not depend on the velocities the velocity distribution is Maxwellian,
hence isotropic (pp. 9 and 10), and the mean kinetic energy of `N` particles in the plane is
`N k T`. The same holds for rigid spheres. -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory

variable {D N : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The canonical average over the phase space. -/
noncomputable def phaseAverage (V : ℝ → ℝ) (kT m : ℝ)
    (G : (Fin N → Fin D → ℝ) → Configuration D N L → ℝ) : ℝ :=
  (∫ z : (Fin N → Fin D → ℝ) × Configuration D N L,
      G z.1 z.2 * Real.exp (-totalEnergy V m z.1 z.2 / kT)) /
    ∫ z : (Fin N → Fin D → ℝ) × Configuration D N L, Real.exp (-totalEnergy V m z.1 z.2 / kT)

/-- The average over the phase space of a function of the momenta is an average over the momenta
alone, since the integrals over the positions separate off. -/
theorem phaseAverage_momenta {V : ℝ → ℝ} {kT m : ℝ}
    (hZ : (∫ x : Configuration D N L, Real.exp (-energy V x / kT)) ≠ 0)
    (G : (Fin N → Fin D → ℝ) → ℝ) :
    phaseAverage (N := N) (D := D) (L := L) V kT m (fun p _ ↦ G p) =
      (∫ p : Fin N → Fin D → ℝ, G p * Real.exp (-(∑ i, ∑ k, p i k ^ 2) / (2 * m * kT))) /
        ∫ p : Fin N → Fin D → ℝ, Real.exp (-(∑ i, ∑ k, p i k ^ 2) / (2 * m * kT)) := by
  simp only [phaseAverage, exp_totalEnergy, ← mul_assoc]
  rw [Measure.volume_eq_prod,
    integral_prod_mul
      (fun p : Fin N → Fin D → ℝ ↦ G p * Real.exp (-(∑ i, ∑ k, p i k ^ 2) / (2 * m * kT)))
      (fun q : Configuration D N L ↦ Real.exp (-energy V q / kT)),
    integral_prod_mul (fun p : Fin N → Fin D → ℝ ↦ Real.exp (-(∑ i, ∑ k, p i k ^ 2) / (2 * m * kT)))
      (fun q : Configuration D N L ↦ Real.exp (-energy V q / kT)),
    mul_div_mul_right _ _ hZ]

section Product

variable {ι E : Type*} [Fintype ι]

private lemma mul_prod_eq [DecidableEq ι] (g w : E → ℝ) (i : ι) (x : ι → E) :
    g (x i) * ∏ j, w (x j) = ∏ j, (if j = i then g (x j) * w (x j) else w (x j)) := by
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j ↦ ite _ _ _) (mem_univ i),
    ite_eq_left rfl, mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj ↦ (ite_eq_right (ne_of_mem_erase hj)).symm

variable [MeasureSpace E] [SigmaFinite (volume : Measure E)]

/-- For a product weight, the average of a function of one variable is its average for the weight of
this variable: the other factors cancel. -/
theorem integral_mul_prod_div (g w : E → ℝ) (hw : (∫ y, w y) ≠ 0) (i : ι) :
    (∫ x : ι → E, g (x i) * ∏ j, w (x j)) / ∫ x : ι → E, ∏ j, w (x j) =
      (∫ y, g y * w y) / ∫ y, w y := by
  classical
  simp only [mul_prod_eq]
  rw [integral_fintype_prod_volume_eq_prod
      (fun (j : ι) (y : E) ↦ if j = i then g y * w y else w y),
    integral_fintype_prod_volume_eq_prod (fun (_ : ι) (y : E) ↦ w y),
    ← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun _ ↦ ∫ y, w y) (mem_univ i)]
  have h : ∏ j ∈ univ.erase i, (∫ y, if j = i then g y * w y else w y) =
      ∏ _j ∈ univ.erase i, ∫ y, w y :=
    prod_congr rfl fun j hj ↦ by simp only [ne_of_mem_erase hj, ite_false]
  simp only [ite_true]
  rw [h, mul_div_mul_right _ _ (prod_ne_zero_iff.mpr fun _ _ ↦ hw)]

/-- For an integrable product weight, a function of one variable that is integrable for the weight
of this variable is integrable for the product. -/
theorem integrable_mul_prod {g w : E → ℝ} (hw : Integrable w) (hg : Integrable fun y ↦ g y * w y)
    (i : ι) : Integrable fun x : ι → E ↦ g (x i) * ∏ j, w (x j) := by
  classical
  simp only [mul_prod_eq]
  refine Integrable.fintype_prod (f := fun j y ↦ if j = i then g y * w y else w y) fun j ↦ ?_
  by_cases h : j = i <;> simp [h, hg, hw]

end Product

/-- The Gaussian weight of all the momenta is a product over the particles. -/
private lemma exp_momenta (c : ℝ) (p : Fin N → Fin D → ℝ) :
    Real.exp (-(∑ i, ∑ k, p i k ^ 2) / c) = ∏ i, Real.exp (-(∑ k, p i k ^ 2) / c) := by
  rw [← Real.exp_sum, ← sum_div, sum_neg_distrib]

/-- The Gaussian weight of the momentum of a particle is a product over the coordinates. -/
private lemma exp_momentum (c : ℝ) (p : Fin D → ℝ) :
    Real.exp (-(∑ k, p k ^ 2) / c) = ∏ k, Real.exp (-c⁻¹ * p k ^ 2) := by
  rw [← Real.exp_sum, ← mul_sum]
  ring_nf

private lemma integral_exp_momentum_ne_zero {c : ℝ} (hc : 0 < c) :
    (∫ p : Fin D → ℝ, Real.exp (-(∑ k, p k ^ 2) / c)) ≠ 0 := by
  simp only [exp_momentum]
  rw [integral_fintype_prod_volume_eq_prod (fun (_ : Fin D) (t : ℝ) ↦ Real.exp (-c⁻¹ * t ^ 2))]
  refine prod_ne_zero_iff.mpr fun k _ ↦ ?_
  rw [integral_gaussian]
  positivity

private lemma integrable_exp_momentum {c : ℝ} (hc : 0 < c) :
    Integrable fun p : Fin D → ℝ ↦ Real.exp (-(∑ k, p k ^ 2) / c) := by
  simp only [exp_momentum]
  exact Integrable.fintype_prod (f := fun (_ : Fin D) (t : ℝ) ↦ Real.exp (-c⁻¹ * t ^ 2))
    fun _ ↦ integrable_exp_neg_mul_sq (inv_pos.mpr hc)

/-- **The Maxwellian distribution** (`IIIA:maxwell`), pp. 9 and 10: whatever the potential, the
momentum of a particle has the density proportional to `exp (-|p|² / 2 m k T)`. -/
theorem phaseAverage_momentum {V : ℝ → ℝ} {kT m : ℝ} (hkT : 0 < kT) (hm : 0 < m)
    (hZ : (∫ x : Configuration D N L, Real.exp (-energy V x / kT)) ≠ 0) (i : Fin N)
    (g : (Fin D → ℝ) → ℝ) :
    phaseAverage (N := N) (D := D) (L := L) V kT m (fun p _ ↦ g (p i)) =
      (∫ p : Fin D → ℝ, g p * Real.exp (-(∑ k, p k ^ 2) / (2 * m * kT))) /
        ∫ p : Fin D → ℝ, Real.exp (-(∑ k, p k ^ 2) / (2 * m * kT)) := by
  rw [phaseAverage_momenta hZ (fun p ↦ g (p i))]
  simp only [exp_momenta]
  exact integral_mul_prod_div g _ (integral_exp_momentum_ne_zero (by positivity)) i

/-- The rotation of the plane by the angle `θ`. -/
private noncomputable def rotation (θ : ℝ) : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) where
  toFun p := ![Real.cos θ * p 0 - Real.sin θ * p 1, Real.sin θ * p 0 + Real.cos θ * p 1]
  invFun p := ![Real.cos θ * p 0 + Real.sin θ * p 1, -Real.sin θ * p 0 + Real.cos θ * p 1]
  left_inv p := by
    ext k
    fin_cases k
    · simp
      linear_combination p 0 * Real.sin_sq_add_cos_sq θ
    · simp
      linear_combination p 1 * Real.sin_sq_add_cos_sq θ
  right_inv p := by
    ext k
    fin_cases k
    · simp
      linear_combination p 0 * Real.sin_sq_add_cos_sq θ
    · simp
      linear_combination p 1 * Real.sin_sq_add_cos_sq θ
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    fin_cases k <;> simp <;> fun_prop
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    fin_cases k <;> simp <;> fun_prop

/-- The rotation preserves the volume of the plane, since its determinant is `1`. -/
private lemma measurePreserving_rotation (θ : ℝ) : MeasurePreserving (rotation θ) := by
  refine ⟨(rotation θ).measurable, ?_⟩
  have hdet : (!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]).det = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination Real.sin_sq_add_cos_sq θ
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (hdet.trans_ne one_ne_zero)
  rw [hdet] at h
  simp only [inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h
  convert h using 2
  ext p k
  fin_cases k <;> simp [rotation, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- **The velocities are isotropic** (`IIIA:isotropic`), p. 10: the distribution of the momentum of
a particle in the plane is unchanged by every rotation. -/
theorem phaseAverage_rotation {V : ℝ → ℝ} {kT m : ℝ} (hkT : 0 < kT) (hm : 0 < m)
    (hZ : (∫ x : Configuration 2 N L, Real.exp (-energy V x / kT)) ≠ 0) (i : Fin N)
    (g : (Fin 2 → ℝ) → ℝ) (θ : ℝ) :
    phaseAverage (N := N) (D := 2) (L := L) V kT m (fun p _ ↦ g
        ![Real.cos θ * p i 0 - Real.sin θ * p i 1, Real.sin θ * p i 0 + Real.cos θ * p i 1]) =
      phaseAverage (N := N) (D := 2) (L := L) V kT m (fun p _ ↦ g (p i)) := by
  rw [phaseAverage_momentum hkT hm hZ i g, phaseAverage_momentum hkT hm hZ i fun p ↦ g
    ![Real.cos θ * p 0 - Real.sin θ * p 1, Real.sin θ * p 0 + Real.cos θ * p 1],
    ← (measurePreserving_rotation θ).integral_comp'
      (fun p : Fin 2 → ℝ ↦ g p * Real.exp (-(∑ k, p k ^ 2) / (2 * m * kT)))]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  have h : ∑ k, rotation θ p k ^ 2 = ∑ k, p k ^ 2 := by
    simp only [rotation, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq θ
  simp only [h]
  rfl

/-- **Rigid spheres** (`IIIA:maxwell`), pp. 9 and 10: the momenta of rigid spheres have the same
averages as those of particles without a potential, since the condition that no two spheres overlap
concerns the positions only. With `phaseAverage_momentum`, `phaseAverage_rotation` and
`phaseAverage_kineticEnergy` for the potential zero, their velocities are Maxwellian and isotropic,
and their mean kinetic energy in the plane is `N kT`. -/
theorem rigid_momenta {kT m d₀ : ℝ}
    (hZ : volume.real {x : Configuration D N L | NoOverlap d₀ x} ≠ 0)
    (G : (Fin N → Fin D → ℝ) → ℝ) :
    (∫ z : (Fin N → Fin D → ℝ) × Configuration D N L in {z | NoOverlap d₀ z.2},
        G z.1 * Real.exp (-(∑ i, ∑ k, z.1 i k ^ 2) / (2 * m * kT))) /
      (∫ z : (Fin N → Fin D → ℝ) × Configuration D N L in {z | NoOverlap d₀ z.2},
        Real.exp (-(∑ i, ∑ k, z.1 i k ^ 2) / (2 * m * kT))) =
      phaseAverage (N := N) (D := D) (L := L) (fun _ ↦ 0) kT m (fun p _ ↦ G p) := by
  have h0 : (∫ x : Configuration D N L, Real.exp (-energy (fun _ ↦ 0) x / kT)) ≠ 0 := by
    have h1 : (volume : Measure (Configuration D N L)) ≠ 0 := by
      intro h
      apply hZ
      simp [h, measureReal_def]
    simp [energy, measureReal_def, ENNReal.toReal_eq_zero_iff, h1]
  rw [phaseAverage_momenta h0]
  have hs : {z : (Fin N → Fin D → ℝ) × Configuration D N L | NoOverlap d₀ z.2} =
      Set.univ ×ˢ {x | NoOverlap d₀ x} := by ext; simp
  have key : ∀ F : (Fin N → Fin D → ℝ) → ℝ,
      ∫ z : (Fin N → Fin D → ℝ) × Configuration D N L in {z | NoOverlap d₀ z.2}, F z.1 =
        (∫ p, F p) * volume.real {x : Configuration D N L | NoOverlap d₀ x} := by
    intro F
    rw [hs, Measure.volume_eq_prod]
    have := setIntegral_prod_mul (μ := volume) (ν := volume) F
      (fun _ : Configuration D N L ↦ (1 : ℝ)) Set.univ {x | NoOverlap d₀ x}
    simpa using this
  rw [key fun p ↦ G p * Real.exp (-(∑ i, ∑ k, p i k ^ 2) / (2 * m * kT)),
    key fun p ↦ Real.exp (-(∑ i, ∑ k, p i k ^ 2) / (2 * m * kT)), mul_div_mul_right _ _ hZ]

private lemma integrable_sq_mul_exp {b : ℝ} (hb : 0 < b) :
    Integrable fun t : ℝ ↦ t ^ 2 * Real.exp (-b * t ^ 2) := by
  simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)

/-- The second moment of the Gaussian weight, by integration of the derivative of
`t exp (-b t²)`. -/
private lemma integral_sq_mul_exp {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-b * t ^ 2) = 1 / (2 * b) * ∫ t : ℝ, Real.exp (-b * t ^ 2) := by
  have h (t : ℝ) : HasDerivAt (fun t ↦ t * Real.exp (-b * t ^ 2))
      (Real.exp (-b * t ^ 2) - 2 * b * (t ^ 2 * Real.exp (-b * t ^ 2))) t := by
    have h₂ : HasDerivAt (fun t : ℝ ↦ -b * t ^ 2) (-b * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (-b)
    refine ((hasDerivAt_id' t).mul h₂.exp).congr_deriv ?_
    ring
  have h₁ := integrable_exp_neg_mul_sq hb
  have h₂ := (integrable_sq_mul_exp hb).const_mul (2 * b)
  have h₀ := integral_eq_zero_of_hasDerivAt_of_integrable h (h₁.sub h₂)
    (integrable_mul_exp_neg_mul_sq hb)
  rw [integral_sub h₁ h₂, integral_const_mul, sub_eq_zero] at h₀
  rw [h₀, one_div, inv_mul_cancel_left₀ (by positivity)]

/-- **The kinetic energy** (`IIIA:kinetic`), p. 10: in equation (10) the mean kinetic energy of `N`
particles in the plane is `N k T`. In dimension `D` it is `N D k T / 2`. -/
theorem phaseAverage_kineticEnergy {V : ℝ → ℝ} {kT m : ℝ} (hkT : 0 < kT) (hm : 0 < m)
    (hZ : (∫ x : Configuration D N L, Real.exp (-energy V x / kT)) ≠ 0) :
    phaseAverage (N := N) (D := D) (L := L) V kT m
        (fun p _ ↦ (∑ i, ∑ k, p i k ^ 2) / (2 * m)) = N * (D * kT / 2) := by
  have hc : 0 < 2 * m * kT := by positivity
  have hb := inv_pos.mpr hc
  have hw := integrable_exp_neg_mul_sq hb
  have hw₀ : (∫ t : ℝ, Real.exp (-(2 * m * kT)⁻¹ * t ^ 2)) ≠ 0 := by
    rw [integral_gaussian]
    positivity
  have hint₁ (k : Fin D) :
      Integrable fun p : Fin D → ℝ ↦ p k ^ 2 * Real.exp (-(∑ k, p k ^ 2) / (2 * m * kT)) := by
    simp only [exp_momentum]
    exact integrable_mul_prod (g := fun t ↦ t ^ 2) hw (integrable_sq_mul_exp hb) k
  have hint (i : Fin N) (k : Fin D) : Integrable fun p : Fin N → Fin D → ℝ ↦
      p i k ^ 2 * Real.exp (-(∑ i, ∑ k, p i k ^ 2) / (2 * m * kT)) := by
    simp only [exp_momenta]
    exact integrable_mul_prod (g := fun p : Fin D → ℝ ↦ p k ^ 2) (integrable_exp_momentum hc)
      (hint₁ k) i
  have hav (i : Fin N) (k : Fin D) :
      (∫ p : Fin N → Fin D → ℝ, p i k ^ 2 *
        Real.exp (-(∑ i, ∑ k, p i k ^ 2) / (2 * m * kT))) /
        (∫ p : Fin N → Fin D → ℝ, Real.exp (-(∑ i, ∑ k, p i k ^ 2) / (2 * m * kT))) = m * kT := by
    simp only [exp_momenta]
    rw [integral_mul_prod_div (fun p : Fin D → ℝ ↦ p k ^ 2) _ (integral_exp_momentum_ne_zero hc) i]
    simp only [exp_momentum]
    rw [integral_mul_prod_div (fun t : ℝ ↦ t ^ 2) _ hw₀ k, integral_sq_mul_exp hb,
      mul_div_cancel_right₀ _ hw₀]
    field_simp
  rw [phaseAverage_momenta hZ (fun p ↦ (∑ i, ∑ k, p i k ^ 2) / (2 * m))]
  simp only [div_mul_eq_mul_div _ (2 * m), sum_mul]
  rw [integral_div, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hint i k,
    div_right_comm, sum_div]
  simp only [integral_finsetSum _ fun k _ ↦ hint _ k, sum_div, hav]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Metropolis1953
