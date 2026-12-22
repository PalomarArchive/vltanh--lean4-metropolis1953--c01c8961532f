module

public import ClusterExpansion.Torus.Limit
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Metropolis1953.Defs
public import Metropolis1953.EquationOfState.Canonical

/-! # The virial expansion of J. E. Mayer and M. G. Mayer for rigid spheres in the plane

J. E. Mayer and M. G. Mayer, *Statistical Mechanics*, John Wiley and Sons, New York, 1940, pp.
277-291: the pressure in powers of the density, with the irreducible cluster integrals as
coefficients. The theorems are those of the package `ClusterExpansion`; they are stated here for
rigid spheres. -/

@[expose] public section

namespace Metropolis1953.Mayer1940

open Finset MeasureTheory Filter Topology

open scoped Classical in
/-- Mayer's function of rigid spheres of diameter `d₀` in the plane: `-1` when the spheres overlap,
and `0` otherwise. -/
noncomputable def rigidDisks (d₀ : ℝ) : RepulsiveInteraction (Fin 2 → ℝ) where
  toFun x := if √(∑ k, x k ^ 2) < d₀ then -1 else 0
  map_neg' x := by simp
  measurable' := Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const
    measurable_const
  neg_one_le' x := by split_ifs <;> norm_num
  nonpos' x := by split_ifs <;> norm_num

/-- The value of Mayer's function of rigid spheres. -/
theorem rigidDisks_apply (d₀ : ℝ) (x : Fin 2 → ℝ) [Decidable (√(∑ k, x k ^ 2) < d₀)] :
    rigidDisks d₀ x = if √(∑ k, x k ^ 2) < d₀ then -1 else 0 := by
  change @ite ℝ _ (Classical.propDecidable _) (-1) 0 = _
  congr

open scoped Classical in
/-- Mayer's function of rigid spheres of diameter `d₀` in the periodic square of side `L`. -/
noncomputable def periodicDisks (d₀ L : ℝ) : RepulsiveInteraction (Fin 2 → AddCircle L) where
  toFun x := if minDist x 0 < d₀ then -1 else 0
  map_neg' x := by simp [minDist]
  measurable' := by
    refine Measurable.ite (measurableSet_lt ?_ measurable_const) measurable_const measurable_const
    unfold minDist
    fun_prop
  neg_one_le' x := by split_ifs <;> norm_num
  nonpos' x := by split_ifs <;> norm_num

/-- The value of Mayer's function of rigid spheres in the periodic square. -/
theorem periodicDisks_apply (d₀ L : ℝ) (x : Fin 2 → AddCircle L) [Decidable (minDist x 0 < d₀)] :
    periodicDisks d₀ L x = if minDist x 0 < d₀ then -1 else 0 := by
  change @ite ℝ _ (Classical.propDecidable _) (-1) 0 = _
  congr

/-- The two functions are the same in the square of side `L` centred at the origin. -/
theorem isPeriodization (d₀ L : ℝ) :
    RepulsiveInteraction.IsPeriodization (rigidDisks d₀) (periodicDisks d₀ L) := by
  classical
  intro x hx
  have hnorm : ∀ k, ‖(x k : AddCircle L)‖ = |x k| := by
    intro k
    have h0 : 0 ≤ L / 2 := (abs_nonneg _).trans (hx k)
    rcases eq_or_ne L 0 with rfl | hL
    · have : x k = 0 := by simpa using hx k
      simp [this]
    · refine (AddCircle.norm_coe_eq_abs_iff L hL).mpr ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ L)]
      exact hx k
  rw [periodicDisks_apply, rigidDisks_apply]
  simp [minDist, hnorm]

/-- The configuration integral of Mayer's theory is the volume of the configurations without
overlap. -/
theorem configIntegral_eq {N : ℕ} {L : ℝ} [Fact (0 < L)] (d₀ : ℝ) :
    (periodicDisks d₀ L).configIntegral volume N = configurationIntegral N d₀ L := by
  classical
  have hpair : ∀ x : Fin N → Fin 2 → AddCircle L,
      SimpleGraph.pairProd ((periodicDisks d₀ L).edge x) univ =
        {x : Configuration 2 N L | NoOverlap d₀ x}.indicator 1 x := by
    intro x
    have hf : ∀ i j, 1 + (periodicDisks d₀ L).edge x s(i, j) =
        if minDist (x i) (x j) < d₀ then 0 else 1 := by
      intro i j
      have : minDist (x i - x j) 0 = minDist (x i) (x j) := by simp [minDist]
      rw [RepulsiveInteraction.edge_mk, periodicDisks_apply, this]
      split_ifs <;> norm_num
    unfold SimpleGraph.pairProd
    by_cases hx : NoOverlap d₀ x
    · rw [Set.indicator_of_mem (show x ∈ {x | NoOverlap d₀ x} from hx)]
      refine prod_eq_one fun e he ↦ ?_
      induction e with | _ i j
      have hij : i ≠ j := by simpa using he
      rw [hf, ite_eq_right (not_lt.mpr (hx i j hij))]
    · rw [Set.indicator_of_notMem (show x ∉ {x | NoOverlap d₀ x} from hx)]
      simp only [NoOverlap, not_forall, not_le] at hx
      obtain ⟨i, j, hij, hlt⟩ := hx
      refine prod_eq_zero (i := s(i, j)) (by simpa using hij) ?_
      rw [hf, ite_eq_left hlt]
  have hmeas : MeasurableSet {x : Configuration 2 N L | NoOverlap d₀ x} := by
    unfold NoOverlap minDist
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le measurable_const (by fun_prop)
  rw [configurationIntegral_eq, RepulsiveInteraction.configIntegral]
  simp_rw [hpair]
  rw [← volume_pi, integral_indicator_one hmeas]

/-- The irreducible integral of `n + 1` spheres of diameter `d₀` is `d₀^(2n)` times that for the
diameter one. -/
theorem irreducibleIntegral_scaling {d₀ : ℝ} (hd : 0 < d₀) (n : ℕ) :
    (rigidDisks d₀).irreducibleIntegral volume n =
      d₀ ^ (2 * n) * (rigidDisks 1).irreducibleIntegral volume n := by
  classical
  have hsmul : ∀ x : Fin 2 → ℝ, rigidDisks d₀ (d₀ • x) = rigidDisks 1 x := by
    intro x
    have : √(∑ k, (d₀ • x) k ^ 2) = d₀ * √(∑ k, x k ^ 2) := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq hd.le]
    rw [rigidDisks_apply, rigidDisks_apply, this]
    congr 1
    rw [eq_iff_iff, ← lt_div_iff₀' hd, div_self hd.ne']
  have hedge : ∀ y : Fin n → Fin 2 → ℝ,
      (rigidDisks d₀).edge (Fin.cons 0 (d₀ • y) : Fin (n + 1) → Fin 2 → ℝ) =
        (rigidDisks 1).edge (Fin.cons 0 y : Fin (n + 1) → Fin 2 → ℝ) := by
    intro y
    have hcons : (Fin.cons 0 (d₀ • y) : Fin (n + 1) → Fin 2 → ℝ) =
        d₀ • (Fin.cons 0 y : Fin (n + 1) → Fin 2 → ℝ) := by
      ext i k
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
    ext e
    induction e with | _ i j
    rw [RepulsiveInteraction.edge_mk, RepulsiveInteraction.edge_mk, hcons, Pi.smul_apply,
      Pi.smul_apply, ← smul_sub, hsmul]
  have h := Measure.integral_comp_smul (volume : Measure (Fin n → Fin 2 → ℝ)) (fun y ↦
    SimpleGraph.twoConnSum ((rigidDisks d₀).edge (Fin.cons 0 y : Fin (n + 1) → Fin 2 → ℝ)) univ) d₀
  have hfin : Module.finrank ℝ (Fin n → Fin 2 → ℝ) = 2 * n := by
    simp [Module.finrank_pi_fintype, mul_comm]
  simp only [hedge, hfin, smul_eq_mul] at h
  rw [abs_of_pos (by positivity)] at h
  unfold RepulsiveInteraction.irreducibleIntegral
  rw [← volume_pi, h, mul_inv_cancel_left₀ (by positivity)]

/-- **The virial expansion of rigid spheres in the plane** (`mayer:expansion`) in the limit of large
systems. For `N` spheres of diameter `d₀` in a periodic square with the area `a` per particle,
`log (Z / N!) / N` tends to `F (a)`; the derivative `P (a)` of `F` is the pressure divided by `kT`,
and up to a multiple of `a⁻⁵`, `P (a) · a = 1 - ∑_{k=2}^5 (k - 1) / k! D_k a^{-(k-1)}` with the
irreducible integrals `D_k` of `k` particles. -/
theorem virial_expansion {d₀ : ℝ} (hd : 0 < d₀) :
    ∃ a₀ > 0, ∃ F P : ℝ → ℝ,
      (∀ a > a₀, Tendsto (fun N : ℕ ↦
        Real.log (configurationIntegral N d₀ √(N * a) / N.factorial) / N) atTop (𝓝 (F a))) ∧
      (∀ a > a₀, HasDerivAt F (P a) a) ∧
      ∃ K, ∀ a > a₀, |P a * a - (1 - ∑ k ∈ Icc (2 : ℕ) 5,
        (k - 1 : ℝ) / k.factorial * (rigidDisks d₀).irreducibleIntegral volume (k - 1) *
          (a⁻¹) ^ (k - 1))| ≤ K * (a⁻¹) ^ 5 := by
  have hrange : ∀ x : Fin 2 → ℝ, (∃ k, d₀ ≤ |x k|) → rigidDisks d₀ x = 0 := by
    classical
    rintro x ⟨k, hk⟩
    rw [rigidDisks_apply, ite_eq_right (not_lt.mpr _)]
    refine hk.trans (Real.abs_le_sqrt ?_)
    exact single_le_sum (f := fun k ↦ x k ^ 2) (fun i _ ↦ sq_nonneg _) (mem_univ k)
  obtain ⟨a₀, ha₀, F, P, h1, h2, h3⟩ := RepulsiveInteraction.exists_virial_expansion two_pos hd
    hrange (periodicDisks d₀) fun L _ ↦ isPeriodization d₀ L
  refine ⟨a₀, ha₀, F, P, fun a ha ↦ ?_, h2, h3 5⟩
  have ha' : 0 < a := ha₀.trans ha
  have hL : ∀ N : ℕ, 0 < if N = 0 then 1 else √(N * a) := by
    intro N
    split_ifs with hN
    · exact one_pos
    · have : 0 < N := Nat.pos_of_ne_zero hN
      positivity
  have (N : ℕ) : Fact (0 < if N = 0 then 1 else √(N * a)) := ⟨hL N⟩
  refine (h1 a ha (fun N ↦ if N = 0 then 1 else √(N * a)) ?_).congr' ?_
  · filter_upwards [eventually_ne_atTop 0] with N hN
    rw [ite_eq_right hN, Real.sq_sqrt (by positivity)]
  · filter_upwards [eventually_ne_atTop 0] with N hN
    rw [configIntegral_eq, ite_eq_right hN]

end Metropolis1953.Mayer1940
