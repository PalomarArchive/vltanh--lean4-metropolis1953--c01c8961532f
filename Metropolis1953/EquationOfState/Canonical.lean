module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Metropolis1953.EquationOfState.ContactVolume

/-! # Section III A: the equation of state in the canonical ensemble

The pressure is `kT` times the derivative of the logarithm of the configuration integral with
respect to the area. Equation (10) gives it by the density `n` of the other particles at the surface
of a particle, the limit of `densityNearContact`, in which the pairs are counted by their distance
in the periodic square and the area is that of the full ring in the Euclidean plane. -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory Filter Topology PeriodicSquare

/-- The configurations in the square `[0, L)²` without overlap have the volume of those of the
periodic square. -/
theorem configurationIntegral_eq {N : ℕ} {L : ℝ} [Fact (0 < L)] (d₀ : ℝ) :
    configurationIntegral N d₀ L = volume.real {x : Configuration 2 N L | NoOverlap d₀ x} :=
  volume_allowedRegion d₀

/-- The distance between two particles scales with the side of the square. -/
private theorem minDist_wrap_smul {L : ℝ} (hL : 0 < L) (a b : Fin 2 → ℝ) :
    minDist (fun k ↦ ((L * a k : ℝ) : AddCircle L)) (fun k ↦ ((L * b k : ℝ) : AddCircle L)) =
      L * minDist (fun k ↦ (a k : AddCircle (1 : ℝ))) (fun k ↦ (b k : AddCircle (1 : ℝ))) := by
  have key : ∀ x : ℝ, ‖((L * x : ℝ) : AddCircle L)‖ = L * ‖(x : AddCircle (1 : ℝ))‖ := by
    intro x
    have := AddCircle.norm_coe_mul (1 : ℝ) x L
    rw [mul_one, abs_of_pos hL] at this
    exact this
  simp only [minDist, ← AddCircle.coe_sub, ← mul_sub, key, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hL.le]

open scoped Pointwise in
/-- An integral over the configurations without overlap in the square of side `L` is one in the unit
square. -/
private theorem setIntegral_allowedRegion_scaling (N : ℕ) (d₀ : ℝ) {L : ℝ} (hL : 0 < L)
    (F : (Fin N → Fin 2 → ℝ) → ℝ) : ∫ x in allowedRegion N d₀ L, F x =
      L ^ (2 * N) * ∫ x in allowedRegion N (d₀ / L) 1, F (L • x) := by
  have hset : L • allowedRegion N (d₀ / L) 1 = allowedRegion N d₀ L := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne']
    have hx : ∀ i j, minDist (fun k ↦ (x i k : AddCircle L)) (fun k ↦ (x j k : AddCircle L)) =
        L * minDist (fun k ↦ (((L⁻¹ • x) i k : ℝ) : AddCircle (1 : ℝ)))
          (fun k ↦ (((L⁻¹ • x) j k : ℝ) : AddCircle (1 : ℝ))) := by
      intro i j
      rw [← minDist_wrap_smul hL]
      simp [hL.ne']
    simp only [allowedRegion, NoOverlap, Set.mem_ofPred_eq, hx, div_le_iff₀' hL]
    simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Ico]
    refine and_congr (forall_congr' fun i ↦ forall_congr' fun k ↦ ?_) Iff.rfl
    rw [mul_nonneg_iff_of_pos_left (inv_pos.2 hL), inv_mul_lt_iff₀ hL, mul_one]
  have hr : Module.finrank ℝ (Fin N → Fin 2 → ℝ) = 2 * N := by
    simp [Module.finrank_pi_fintype, mul_comm]
  rw [Measure.setIntegral_comp_smul_of_pos _ _ _ hL, hset, hr, smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity)]

/-- **The equivalent problem** (`IIIB:scaling`), pp. 10 and 11: a fixed diameter `d₀` in a square of
side `L` is equivalent to the diameter `d₀ / L` in the unit square. -/
theorem configurationIntegral_scaling (N : ℕ) (d₀ : ℝ) {L : ℝ} (hL : 0 < L) :
    configurationIntegral N d₀ L = L ^ (2 * N) * configurationIntegral N (d₀ / L) 1 := by
  simpa [configurationIntegral] using setIntegral_allowedRegion_scaling N d₀ hL fun _ ↦ 1

/-- The same for the density near the surface of a particle: `n A` depends on `d₀ / L` only
(`IIIB:scaling`). -/
theorem densityNearContact_scaling (N : ℕ) (d₀ : ℝ) {L : ℝ} (hL : 0 < L) (ε : ℝ) :
    densityNearContact N d₀ L ε * L ^ 2 = densityNearContact N (d₀ / L) 1 (ε / L) := by
  unfold densityNearContact
  rw [setIntegral_allowedRegion_scaling N d₀ hL, configurationIntegral_scaling N d₀ hL,
    mul_div_mul_left _ _ (by positivity)]
  have h : ∀ x : Fin N → Fin 2 → ℝ, ∀ i j,
      minDist (fun k ↦ (((L • x) i k : ℝ) : AddCircle L))
        (fun k ↦ (((L • x) j k : ℝ) : AddCircle L)) < d₀ + ε ↔
      minDist (fun k ↦ (x i k : AddCircle (1 : ℝ))) (fun k ↦ (x j k : AddCircle (1 : ℝ))) <
        d₀ / L + ε / L := by
    intro x i j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [minDist_wrap_smul hL, ← add_div, lt_div_iff₀' hL]
  simp only [h]
  have hπ : (N : ℝ) * (Real.pi * (d₀ + ε) ^ 2 - Real.pi * d₀ ^ 2) =
      L ^ 2 * (N * (Real.pi * (d₀ / L + ε / L) ^ 2 - Real.pi * (d₀ / L) ^ 2)) := by
    field_simp
  rw [hπ, div_mul_eq_mul_div, mul_comm _ (L ^ 2), mul_div_mul_left _ _ (by positivity)]

/-- **Equation (10) in the canonical ensemble** (`eq:10-canonical`), p. 10. When the configurations
without overlap have a positive volume, the average density of the other particles near the surface
of a particle has a limit `n` at the surface, and the pressure `P = kT d(log Z) / dA` satisfies
`P A = N kT (1 + π d₀² n / 2)`.

The density is `densityNearContact`: the pairs are counted by their distance in the periodic square,
and their number is divided by the area of the full ring in the Euclidean plane, also when a part of
the ring lies outside the square. For `N = 0` there is no surface; the density is zero by the
convention `x / 0 = 0`, and the pressure is zero.

Departure from the paper: it derives the equation for the motion of the spheres, from the virial
theorem and the mean force of the collisions, and that argument is `RigidMotion.equation10`. The
averages of its method are those of the canonical ensemble, in which no motion enters. The proof
here uses the scaling `Z(A) = A^N z(d₀ / √A)` and the derivative of `z`. -/
theorem equation10 {N : ℕ} {d₀ A : ℝ} (hd : 0 < d₀) (hA : 0 < A)
    (hZ : 0 < configurationIntegral N d₀ √A) (kT : ℝ) :
    ∃ n, Tendsto (densityNearContact N d₀ √A) (𝓝[>] 0) (𝓝 n) ∧
      HasDerivAt (fun A ↦ kT * Real.log (configurationIntegral N d₀ √A))
        (N * kT / A * (1 + Real.pi * d₀ ^ 2 * n / 2)) A := by
  have hL : 0 < √A := Real.sqrt_pos.2 hA
  have hsq : √A ^ 2 = A := Real.sq_sqrt hA.le
  have hδ : 0 < d₀ / √A := div_pos hd hL
  have hz : 0 < configurationIntegral N (d₀ / √A) 1 := by
    rw [configurationIntegral_scaling N d₀ hL] at hZ
    exact pos_of_mul_pos_right hZ (by positivity)
  obtain ⟨n, hn, h2⟩ := exists_hasDerivAt_volume_noOverlap N hδ hz
  refine ⟨n / A, ?_, ?_⟩
  · have h1 : Tendsto (fun ε ↦ ε / √A) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using ((continuous_id.div_const √A).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε using div_pos hε hL
    refine ((hn.comp h1).div_const A).congr fun ε ↦ ?_
    rw [Function.comp_apply, ← densityNearContact_scaling N d₀ hL, hsq,
      mul_div_cancel_right₀ _ hA.ne']
  · -- `log Z(A) = N log A + log z(d₀ / √A)`
    have h1 : (fun A ↦ kT * Real.log (configurationIntegral N d₀ √A)) =ᶠ[𝓝 A]
        fun A ↦ kT * (N * Real.log A + Real.log (configurationIntegral N (d₀ / √A) 1)) := by
      have hc : ContinuousAt (fun A ↦ configurationIntegral N (d₀ / √A) 1) A :=
        h2.continuousAt.comp (f := fun A ↦ d₀ / √A)
          (continuousAt_const.div Real.continuous_sqrt.continuousAt hL.ne')
      filter_upwards [lt_mem_nhds hA, hc.eventually_const_lt hz] with B hB hzB
      rw [configurationIntegral_scaling N d₀ (Real.sqrt_pos.2 hB), pow_mul, Real.sq_sqrt hB.le,
        Real.log_mul (by positivity) hzB.ne', Real.log_pow]
    refine HasDerivAt.congr_of_eventuallyEq ?_ h1
    have h3 : HasDerivAt (fun A ↦ d₀ / √A) (-(d₀ * (1 / (2 * √A))) / √A ^ 2) A := by
      simpa using (hasDerivAt_const A d₀).fun_div (Real.hasDerivAt_sqrt hA.ne') hL.ne'
    have h4 := HasDerivAt.comp (h := fun A ↦ d₀ / √A)
      (h₂ := fun t ↦ configurationIntegral N t 1) A h2 h3
    have h5 := ((Real.hasDerivAt_log hA.ne').const_mul (N : ℝ)).fun_add (h4.log hz.ne')
    refine (h5.const_mul kT).congr_deriv ?_
    have h6 : -(Real.pi * (d₀ / √A) * N * n * configurationIntegral N (d₀ / √A) 1) *
        (-(d₀ * (1 / (2 * √A))) / √A ^ 2) / configurationIntegral N (d₀ / √A) 1 =
          Real.pi * d₀ ^ 2 * N * n / (2 * √A ^ 2 * √A ^ 2) := by
      field_simp
    rw [Function.comp_apply, h6, hsq]
    field_simp

end Metropolis1953
