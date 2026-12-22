module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Metropolis1953.Basic.DiscIntersection
public import Metropolis1953.Defs

/-! # Section V: the values of the coefficients

The integrals `A₃,₃`, `A₄,₄` and `A₄,₅` in closed form, and the numbers of equation (14). -/

@[expose] public section

namespace Metropolis1953

open MeasureTheory DiscIntersection

/-- The bonds are established on a measurable set of positions. -/
private theorem measurableSet_bonds {n : ℕ} (bonds : List (Fin (n + 1) × Fin (n + 1))) :
    MeasurableSet {y : Fin n → Fin 2 → ℝ | ∀ b ∈ bonds,
      √(∑ k, ((Fin.cons 0 y : Fin (n + 1) → Fin 2 → ℝ) b.1 k -
        (Fin.cons 0 y : Fin (n + 1) → Fin 2 → ℝ) b.2 k) ^ 2) < 1} := by
  have h (j : Fin (n + 1)) (k : Fin 2) :
      Measurable fun y : Fin n → Fin 2 → ℝ ↦ (Fin.cons 0 y : Fin (n + 1) → Fin 2 → ℝ) j k := by
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp
    · simp only [Fin.cons_succ]
      fun_prop
  simp only [Set.ofPred_forall]
  exact .biInter bonds.finite_toSet.countable fun b _ ↦ measurableSet_lt
    (Finset.measurable_sum _ fun k _ ↦ ((h b.1 k).sub (h b.2 k)).pow_const 2).sqrt measurable_const

/-- The cluster integral with the positions of the particles in `ℂ`. -/
theorem bondedVolume_eq_complex (n : ℕ) (bonds : List (Fin (n + 1) × Fin (n + 1))) :
    bondedVolume n bonds = volume.real {z : Fin n → ℂ | ∀ b ∈ bonds,
      ‖(Fin.cons 0 z : Fin (n + 1) → ℂ) b.1 - (Fin.cons 0 z : Fin (n + 1) → ℂ) b.2‖ < 1} /
      Real.pi ^ n := by
  have h := volume_preserving_pi fun _ : Fin n ↦ Complex.volume_preserving_equiv_pi
  rw [bondedVolume, measureReal_def,
    ← h.measure_preimage (measurableSet_bonds bonds).nullMeasurableSet, measureReal_def]
  congr 3
  ext z
  have hcons (a : Fin (n + 1)) :
      (Fin.cons 0 (fun j ↦ Complex.measurableEquivPi (z j)) : Fin (n + 1) → Fin 2 → ℝ) a =
        ![((Fin.cons 0 z : Fin (n + 1) → ℂ) a).re, ((Fin.cons 0 z : Fin (n + 1) → ℂ) a).im] := by
    refine Fin.cases ?_ (fun j ↦ ?_) a
    · ext k
      fin_cases k <;> simp
    · simp
  refine forall₂_congr fun b _ ↦ ?_
  change √(∑ k, ((Fin.cons 0 (fun j ↦ Complex.measurableEquivPi (z j)) :
      Fin (n + 1) → Fin 2 → ℝ) b.1 k -
    (Fin.cons 0 (fun j ↦ Complex.measurableEquivPi (z j)) :
      Fin (n + 1) → Fin 2 → ℝ) b.2 k) ^ 2) < 1 ↔ _
  rw [hcons, hcons, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
  simp [sq]

/-- The cluster integral with the positions of the particles in `ℂ`, and the position of the
particle `i + 1` set apart from the others. -/
private theorem bondedVolume_eq_insertNth (m : ℕ) (i : Fin (m + 1))
    (bonds : List (Fin (m + 2) × Fin (m + 2))) :
    bondedVolume (m + 1) bonds = volume.real {p : ℂ × (Fin m → ℂ) | ∀ b ∈ bonds,
      ‖(Fin.cons 0 (i.insertNth p.1 p.2 : Fin (m + 1) → ℂ) : Fin (m + 2) → ℂ) b.1 -
        (Fin.cons 0 (i.insertNth p.1 p.2 : Fin (m + 1) → ℂ) : Fin (m + 2) → ℂ) b.2‖ < 1} /
      Real.pi ^ (m + 1) := by
  rw [bondedVolume_eq_complex, measureReal_def, measureReal_def,
    ← (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) i).symm.measure_preimage_equiv]
  rfl

/-- **The triangle** (`V:algebraic`), p. 14. The paper does not print the value. -/
theorem A33_eq : A33 = 1 - 3 * √3 / (4 * Real.pi) := by
  have h : A33 = 2 * Real.pi * (∫ r in (0 : ℝ)..1, r * commonArea r ^ 1) / Real.pi ^ 2 := by
    rw [A33, bondedVolume_eq_insertNth 1 0, ← volume_real_inter_discs 1 zero_le_one]
    congr 2
    ext ⟨w, u⟩
    have hz : (Fin.cons 0 (Fin.insertNth 0 w u : Fin 2 → ℂ) : Fin 3 → ℂ) = ![0, w, u 0] := by
      ext j
      fin_cases j <;> rfl
    simp only [Set.mem_ofPred_eq, hz, List.forall_mem_cons, List.not_mem_nil, Matrix.cons_val,
      zero_sub, sub_zero, norm_neg, norm_sub_rev w, Fin.forall_fin_one, IsEmpty.forall_iff]
    tauto
  have hpi := Real.pi_ne_zero
  rw [h, integral_mul_commonArea_one]
  field_simp
  ring

/-- **The square** (`V:algebraic`), p. 14. The paper does not print the value. -/
theorem A44_eq : A44 = 1 - 16 / (3 * Real.pi ^ 2) := by
  have h : A44 = 2 * Real.pi * (∫ r in (0 : ℝ)..2, r * commonArea r ^ 2) / Real.pi ^ 3 := by
    rw [A44, bondedVolume_eq_insertNth 2 1, ← volume_real_inter_discs 2 zero_le_two]
    congr 2
    ext ⟨w, u⟩
    have hz : (Fin.cons 0 (Fin.insertNth 1 w u : Fin 3 → ℂ) : Fin 4 → ℂ) = ![0, u 0, w, u 1] := by
      ext j
      fin_cases j <;> rfl
    have hw : ‖w‖ ≤ ‖u 0‖ + ‖u 0 - w‖ := by
      rw [norm_sub_rev]
      exact norm_le_norm_add_norm_sub' w (u 0)
    simp only [Set.mem_ofPred_eq, hz, List.forall_mem_cons, List.not_mem_nil, Matrix.cons_val,
      zero_sub, sub_zero, norm_neg, norm_sub_rev w, Fin.forall_fin_two, IsEmpty.forall_iff]
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄, -⟩
      exact ⟨by linarith, ⟨h₁, h₂⟩, h₄, h₃⟩
    · tauto
  have hpi := Real.pi_ne_zero
  rw [h, integral_mul_commonArea_sq_two]
  field_simp
  ring

/-- **The square with a diagonal** (`V:algebraic`), p. 14. The paper does not print the value. -/
theorem A45_eq : A45 = 1 - √3 / Real.pi - 5 / (6 * Real.pi ^ 2) := by
  have h : A45 = 2 * Real.pi * (∫ r in (0 : ℝ)..1, r * commonArea r ^ 2) / Real.pi ^ 3 := by
    rw [A45, bondedVolume_eq_insertNth 2 1, ← volume_real_inter_discs 2 zero_le_one]
    congr 2
    ext ⟨w, u⟩
    have hz : (Fin.cons 0 (Fin.insertNth 1 w u : Fin 3 → ℂ) : Fin 4 → ℂ) = ![0, u 0, w, u 1] := by
      ext j
      fin_cases j <;> rfl
    simp only [Set.mem_ofPred_eq, hz, List.forall_mem_cons, List.not_mem_nil, Matrix.cons_val,
      zero_sub, sub_zero, norm_neg, norm_sub_rev w, Fin.forall_fin_two, IsEmpty.forall_iff]
    tauto
  have hpi := Real.pi_ne_zero
  rw [h, integral_mul_commonArea_sq_one]
  field_simp
  ring

/-- **Equation (14), the first two coefficients** (`eq:14`), p. 15: `C₁ = 1.813799` and
`C₂ = 2.57269`. -/
theorem equation14 : |C₁ - 1.813799| < 0.0000005 ∧ |C₂ - 2.57269| < 0.000005 := by
  have hpi := Real.pi_pos
  have h₁ := Real.pi_gt_d20
  have h₂ := Real.pi_lt_d20
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h₃ : 1.7320508 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h₄ : √3 < 1.7320509 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hC₁ : C₁ = Real.pi * √3 / 3 := by
    rw [C₁]
    field_simp
    linear_combination -h3
  have hC₂ : C₂ = 4 * Real.pi ^ 2 / 9 - Real.pi * √3 / 3 := by
    rw [C₂, A33_eq]
    field_simp
    ring
  have hl : 3.1415926 * 1.7320508 < Real.pi * √3 := by gcongr; linarith
  have hu : Real.pi * √3 < 3.1415927 * 1.7320509 := by gcongr; linarith
  have hl' : 3.1415926 ^ 2 < Real.pi ^ 2 := by gcongr; linarith
  have hu' : Real.pi ^ 2 < 3.1415927 ^ 2 := by gcongr; linarith
  rw [hC₁, hC₂]
  norm_num at hl hu hl' hu'
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

/-- **Equation (14), the third coefficient** (`eq:14`, `V:ratio`), p. 15: with the measured value
`0.752 A₄,₅` in the place of `A₄,₆`, equation (13) gives the printed `C₃ = 3.179`, up to the
rounding of the ratio. The paper prints the ratio as `A₄,₆ / A₄,₄`; with `0.752 A₄,₄` the
coefficient would be less than `2.76`. -/
theorem equation14_C₃ :
    |Real.pi ^ 3 * (6 * A45 - 3 * A44 - 0.752 * A45) / 3 ^ (3 / 2 : ℝ) - 3.179| < 0.001 ∧
      Real.pi ^ 3 * (6 * A45 - 3 * A44 - 0.752 * A44) / 3 ^ (3 / 2 : ℝ) < 2.76 := by
  have hpi := Real.pi_pos
  have h₁ := Real.pi_gt_d20
  have h₂ := Real.pi_lt_d20
  have h₃ : 1.7320508 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h₄ : √3 < 1.7320509 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * √3 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h44 : Real.pi ^ 3 * A44 = Real.pi ^ 3 - 16 * Real.pi / 3 := by
    rw [A44_eq]
    field_simp
  have h45 : Real.pi ^ 3 * A45 = Real.pi ^ 3 - √3 * Real.pi ^ 2 - 5 * Real.pi / 6 := by
    rw [A45_eq]
    field_simp
  have hl' : √3 * Real.pi ^ 2 < 1.7320509 * 3.1415927 ^ 2 := by gcongr; linarith
  have hu' : 1.7320508 * 3.1415926 ^ 2 < √3 * Real.pi ^ 2 := by gcongr; linarith
  have hl : 3.1415926 ^ 3 < Real.pi ^ 3 := by gcongr; linarith
  have hu : Real.pi ^ 3 < 3.1415927 ^ 3 := by gcongr; linarith
  norm_num at hl hu hl' hu'
  have h0 : 0 < 3 * √3 := by positivity
  constructor
  · have hC : Real.pi ^ 3 * (6 * A45 - 3 * A44 - 0.752 * A45) / 3 ^ (3 / 2 : ℝ) =
        (5.248 * (Real.pi ^ 3 * A45) - 3 * (Real.pi ^ 3 * A44)) / (3 * √3) := by
      rw [h3]
      ring
    rw [hC, h44, h45, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ h0, div_lt_iff₀ h0]
    constructor <;> linarith
  · have hC : Real.pi ^ 3 * (6 * A45 - 3 * A44 - 0.752 * A44) / 3 ^ (3 / 2 : ℝ) =
        (6 * (Real.pi ^ 3 * A45) - 3.752 * (Real.pi ^ 3 * A44)) / (3 * √3) := by
      rw [h3]
      ring
    rw [hC, h44, h45, div_lt_iff₀ h0]
    linarith

/-- **Equation (14), the fourth coefficient** (`eq:14`), p. 15: with the measured value `0.585` in
the place of the sum over the diagrams, equation (13) with the factor `8 π⁴ / 135` gives the
coefficient `3.38` printed in (14). The paper prints the factor as `8 π³ / 135` (pp. 14 and 15),
with which the coefficient would be less than `1.08`. -/
theorem equation14_C₄ :
    |8 * Real.pi ^ 4 / 135 * 0.585 - 3.38| < 0.005 ∧ 8 * Real.pi ^ 3 / 135 * 0.585 < 1.08 := by
  have h₁ := Real.pi_gt_d20
  have h₂ := Real.pi_lt_d20
  have hl : 3.1415 ^ 4 < Real.pi ^ 4 := by gcongr; linarith
  have hu : Real.pi ^ 4 < 3.1416 ^ 4 := by gcongr; linarith
  have hu' : Real.pi ^ 3 < 3.1416 ^ 3 := by gcongr; linarith
  norm_num at hl hu hu'
  refine ⟨?_, by linarith⟩
  rw [abs_lt]
  constructor <;> linarith

end Metropolis1953
