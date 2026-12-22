module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The virial theorem of Clausius

R. Clausius, "Ueber einen auf die Wärme anwendbaren mechanischen Satz", Ann. Phys. 217 (1870),
124-130: in a stationary motion the mean kinetic energy is equal to the mean virial,
`-1/2 ∑ X_i · r_i`, where `X_i` is the force on the particle `i` and `r_i` its position. -/

@[expose] public section

namespace Metropolis1953.Clausius1870

open Finset Filter Topology

variable {N D : ℕ}

/-- **The virial theorem** (`clausius:virial`). For a motion with bounded positions `r` and
velocities `v` under the continuous forces `X`, the time average of twice the kinetic energy plus
`∑ X_i · r_i` tends to zero. -/
theorem virial_theorem {m : ℝ} {r v X : ℝ → Fin N → Fin D → ℝ}
    (hr : ∀ t i k, HasDerivAt (fun t ↦ r t i k) (v t i k) t)
    (hv : ∀ t i k, HasDerivAt (fun t ↦ m * v t i k) (X t i k) t)
    (hX : ∀ i k, Continuous fun t ↦ X t i k)
    (hrb : ∃ K, ∀ t i k, |r t i k| ≤ K) (hvb : ∃ K, ∀ t i k, |v t i k| ≤ K) :
    Tendsto (fun T ↦ (∫ t in (0 : ℝ)..T,
        (2 * (m / 2 * ∑ i, ∑ k, v t i k ^ 2) + ∑ i, ∑ k, X t i k * r t i k)) / T) atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := hrb
  obtain ⟨B, hB⟩ := hvb
  -- the derivative of `∑ m v · r` is twice the kinetic energy plus `∑ X · r`
  have hderiv : ∀ t, HasDerivAt (fun t ↦ ∑ i, ∑ k, m * v t i k * r t i k)
      (2 * (m / 2 * ∑ i, ∑ k, v t i k ^ 2) + ∑ i, ∑ k, X t i k * r t i k) t := by
    intro t
    have h := HasDerivAt.fun_sum (u := univ) fun i _ ↦
      HasDerivAt.fun_sum (u := univ) fun k _ ↦ (hv t i k).mul (hr t i k)
    convert h using 1
    rw [show 2 * (m / 2 * ∑ i, ∑ k, v t i k ^ 2) = m * ∑ i, ∑ k, v t i k ^ 2 by ring]
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ by ring
  have hcont : Continuous fun t ↦
      2 * (m / 2 * ∑ i, ∑ k, v t i k ^ 2) + ∑ i, ∑ k, X t i k * r t i k := by
    have hrc : ∀ i k, Continuous fun t ↦ r t i k := fun i k ↦
      continuous_iff_continuousAt.2 fun t ↦ (hr t i k).continuousAt
    have hvc : ∀ i k, Continuous fun t ↦ m * v t i k := fun i k ↦
      continuous_iff_continuousAt.2 fun t ↦ (hv t i k).continuousAt
    have h2 : ∀ t i k, 2 * (m / 2 * v t i k ^ 2) = (m * v t i k) ^ 2 / m := by
      intro t i k
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · field_simp
    simp only [mul_sum, h2]
    fun_prop
  have hint : ∀ T, ∫ t in (0 : ℝ)..T,
      (2 * (m / 2 * ∑ i, ∑ k, v t i k ^ 2) + ∑ i, ∑ k, X t i k * r t i k) =
      ∑ i, ∑ k, m * v T i k * r T i k - ∑ i, ∑ k, m * v 0 i k * r 0 i k := fun T ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont.intervalIntegrable 0 T)
  have hbound : ∀ T, |∑ i, ∑ k, m * v T i k * r T i k| ≤
      ∑ _i : Fin N, ∑ _k : Fin D, |m| * B * A := by
    refine fun T ↦ (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ ↦
      (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun k _ ↦ ?_
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB T i k)
    rw [abs_mul, abs_mul]
    gcongr
    exacts [hB T i k, hA T i k]
  set C := ∑ _i : Fin N, ∑ _k : Fin D, |m| * B * A
  simp only [hint]
  refine squeeze_zero_norm' (a := fun T ↦ (C + C) / T) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hT]
  gcongr
  exact (abs_sub _ _).trans (add_le_add (hbound T) (hbound 0))

end Metropolis1953.Clausius1870
