module

public import Metropolis1953.Method.Moves

/-! # Section II: rigid spheres

For rigid spheres the energy is zero or infinite, and a move is made or not without a game of chance
(pp. 8 and 9). The method is not ergodic for every diameter: three spheres in a square with periodic
boundary conditions can be locked in a cyclic order. -/

@[expose] public section

namespace Metropolis1953

variable {D N : ℕ} {L : ℝ}

/-- Without overlap the energy of rigid spheres, with the finite height `K`, is zero. -/
private theorem energy_rigid_eq_zero {d₀ : ℝ} {x : Configuration D N L} (h : NoOverlap d₀ x)
    (K : ℝ) : energy (fun r ↦ if r < d₀ then K else 0) x = 0 := by
  rw [energy, Finset.sum_eq_zero, mul_zero]
  intro i _
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  exact ite_eq_right (h i j (Finset.mem_filter.1 hj).2.symm).not_gt

/-- With an overlap the energy of rigid spheres, with the finite height `K`, is at least `K`. -/
private theorem le_energy_rigid {d₀ : ℝ} {x : Configuration D N L} (h : ¬ NoOverlap d₀ x) {K : ℝ}
    (hK : 0 ≤ K) : K ≤ energy (fun r ↦ if r < d₀ then K else 0) x := by
  classical
  simp only [NoOverlap, not_forall, not_le] at h
  obtain ⟨i, j, hij, hd⟩ := h
  have h0 : ∀ a b, 0 ≤ if minDist (x a) (x b) < d₀ then K else 0 := fun a b ↦ by
    split_ifs <;> simp [hK]
  have hle : ∀ a b, a ≠ b → minDist (x a) (x b) < d₀ →
      K ≤ ∑ c with c ≠ a, if minDist (x a) (x c) < d₀ then K else 0 := fun a b hab hd ↦ by
    refine le_trans (by rw [ite_eq_left hd]) (Finset.single_le_sum (fun c _ ↦ h0 a c)
      (Finset.mem_filter.2 ⟨Finset.mem_univ b, hab.symm⟩))
  have h2 := Finset.add_le_sum (s := Finset.univ)
    (f := fun a ↦ ∑ c with c ≠ a, if minDist (x a) (x c) < d₀ then K else 0)
    (fun a _ ↦ Finset.sum_nonneg fun c _ ↦ h0 a c) (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hi := hle i j hij hd
  have hj := hle j i hij.symm (by simpa only [minDist, norm_sub_rev] using hd)
  rw [energy]
  linarith

/-- If the height is large enough for the random number `u.2`, a move from a configuration without
overlap is allowed when it leads to no overlap. -/
private theorem move_rigid_eq_ite {d₀ α kT : ℝ} (hkT : 0 < kT) (i : Fin N) {x : Configuration D N L}
    (h : NoOverlap d₀ x) {u : (Fin D → ℝ) × ℝ} (hu : 0 < u.2) {K : ℝ} (hK : 0 < K)
    (hKu : -kT * Real.log u.2 ≤ K) [Decidable (NoOverlap d₀ (displaced α i x u.1))] :
    move (fun r ↦ if r < d₀ then K else 0) kT α i x u =
      if NoOverlap d₀ (displaced α i x u.1) then displaced α i x u.1 else x := by
  rw [move, energy_rigid_eq_zero h]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    have hE := le_energy_rigid h2 hK.le
    rcases h1 with h1 | h1
    · linarith
    · rw [← Real.log_lt_iff_lt_exp hu, sub_zero, lt_div_iff₀ hkT] at h1
      linarith
  · exact absurd (Or.inl (energy_rigid_eq_zero h2 K).le) h1
  · rfl

variable [NeZero N]

/-- A move never makes rigid spheres overlap (`II:rigid`). -/
theorem noOverlap_rigidRun {d₀ α : ℝ} {x₀ : Configuration D N L} (h₀ : NoOverlap d₀ x₀)
    (ξ : ℕ → Fin D → ℝ) (n : ℕ) : NoOverlap d₀ (rigidRun d₀ α x₀ ξ n) := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [rigidRun]
    split_ifs with h
    · exact h
    · exact ih

/-- **No game of chance** (`II:rigid`), pp. 8 and 9: rigid spheres are the particles with the
potential `K` for distances less than `d₀`, and zero from there on, where `K` is infinite. For a
configuration without overlap at first, a fixed sequence `u` of random numbers, with `ξ₃ > 0` in
every move, and a fixed number `n` of moves, there is a `K₀` such that for every finite `K ≥ K₀` the
general method has the same configuration after `n` moves as the method for rigid spheres. `K₀` may
depend on `u` and `n`: for a fixed finite `K` a move from a configuration without overlap to one
with an overlap is allowed with the positive probability `exp (-ΔE / kT)`. -/
theorem run_eq_rigidRun {d₀ α kT : ℝ} (hkT : 0 < kT) {x₀ : Configuration D N L}
    (h₀ : NoOverlap d₀ x₀)
    {u : ℕ → (Fin D → ℝ) × ℝ} (hu : ∀ m, 0 < (u m).2) (n : ℕ) :
    ∃ K₀, ∀ K ≥ K₀, run (fun r ↦ if r < d₀ then K else 0) kT α x₀ u n =
      rigidRun d₀ α x₀ (fun m ↦ (u m).1) n := by
  classical
  induction n with
  | zero => exact ⟨0, fun _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨K₀, hK₀⟩ := ih
    refine ⟨max K₀ (max 1 (-kT * Real.log (u n).2)), fun K hK ↦ ?_⟩
    rw [ge_iff_le, max_le_iff, max_le_iff] at hK
    rw [run, rigidRun, hK₀ K hK.1]
    exact move_rigid_eq_ite hkT _ (noOverlap_rigidRun h₀ _ n) (hu n) (by linarith) hK.2.2

/-! ### The cyclic order of three points of the circle of length `1` -/

/-- The representative of a point of the circle of length `1` in `[0, 1)`. -/
private noncomputable def circleRep (a : AddCircle (1 : ℝ)) : ℝ := AddCircle.equivIco 1 0 a

/-- The representative of a point is a number that it comes from. -/
private theorem coe_circleRep (a : AddCircle (1 : ℝ)) : (circleRep a : AddCircle (1 : ℝ)) = a :=
  AddCircle.coe_equivIco

/-- A number of `[0, 1)` represents its point. -/
private theorem circleRep_coe {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    circleRep (t : AddCircle (1 : ℝ)) = t :=
  AddCircle.equivIco_coe_of_mem ⟨h0, by simpa using h1⟩

/-- A number of `[-1, 0)` represents its point after the addition of `1`. -/
private theorem circleRep_coe_of_neg {t : ℝ} (h0 : -1 ≤ t) (h1 : t < 0) :
    circleRep (t : AddCircle (1 : ℝ)) = t + 1 := by
  rw [← circleRep_coe (t := t + 1) (by linarith) (by linarith), AddCircle.coe_add_period]

/-- The distance of a point of the circle from `0` is at most the absolute value of a number that it
comes from. -/
private theorem norm_coe_le_abs (t : ℝ) : ‖(t : AddCircle (1 : ℝ))‖ ≤ |t| := by
  simpa [UnitAddCircle.norm_eq] using round_le t 0

/-- The representative of a point at a distance more than `δ` from `0` is in `(δ, 1 - δ)`. -/
private theorem circleRep_mem_Ioo {δ : ℝ} {a : AddCircle (1 : ℝ)} (h : δ < ‖a‖) :
    δ < circleRep a ∧ circleRep a < 1 - δ := by
  have hm : circleRep a ∈ Set.Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco 1 0 a).property
  rw [← coe_circleRep a, UnitAddCircle.norm_eq] at h
  have h0 := h.trans_le (round_le (circleRep a) 0)
  have h1 := h.trans_le (round_le (circleRep a) 1)
  rw [Int.cast_zero, sub_zero, abs_of_nonneg hm.1] at h0
  rw [Int.cast_one, abs_sub_comm, abs_of_nonneg (by linarith [hm.2])] at h1
  exact ⟨h0, by linarith⟩

/-- The representatives of opposite points add up to `1`. -/
private theorem circleRep_neg {a : AddCircle (1 : ℝ)} (h : 0 < ‖a‖) :
    circleRep (-a) = 1 - circleRep a := by
  obtain ⟨h0, h1⟩ := circleRep_mem_Ioo h
  have : -a = ((1 - circleRep a : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_sub, coe_circleRep, AddCircle.coe_period, zero_sub]
  rw [this, circleRep_coe (by linarith) (by linarith)]

/-- Two points at distances more than `1 / 10` from `0`, and at most `1 / 10` from each other, have
representatives at most `1 / 10` from each other. -/
private theorem abs_circleRep_sub_le {a b : AddCircle (1 : ℝ)} (ha : 1 / 10 < ‖a‖)
    (hb : 1 / 10 < ‖b‖) (h : ‖b - a‖ ≤ 1 / 10) : |circleRep b - circleRep a| ≤ 1 / 10 := by
  obtain ⟨ha0, ha1⟩ := circleRep_mem_Ioo ha
  obtain ⟨hb0, hb1⟩ := circleRep_mem_Ioo hb
  rw [← coe_circleRep a, ← coe_circleRep b, ← AddCircle.coe_sub, UnitAddCircle.norm_eq] at h
  have hr : round (circleRep b - circleRep a) = 0 := by
    have h1 : |(round (circleRep b - circleRep a) : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]
    rw [← Int.cast_abs] at h1
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rwa [hr, Int.cast_zero, sub_zero] at h

/-- The cyclic order of three points of the circle of length `1`: the sum of the lengths of the arcs
from the first to the second point, from this to the third, and from the third to the first, all in
the positive direction, less `3 / 2`. It is `-1 / 2` or `1 / 2` for distinct points. -/
private noncomputable def cyclicOrder (a b c : AddCircle (1 : ℝ)) : ℝ :=
  circleRep (b - a) + circleRep (c - b) + circleRep (a - c) - 3 / 2

/-- The cyclic order does not depend on which of the points is the first. -/
private theorem cyclicOrder_rotate (a b c : AddCircle (1 : ℝ)) :
    cyclicOrder b c a = cyclicOrder a b c := by
  rw [cyclicOrder, cyclicOrder]
  ring

/-- An interchange of two points changes the sign of the cyclic order. -/
private theorem cyclicOrder_swap {a b c : AddCircle (1 : ℝ)} (hab : 0 < ‖b - a‖) (hbc : 0 < ‖c - b‖)
    (hca : 0 < ‖a - c‖) : cyclicOrder b a c = -cyclicOrder a b c := by
  have h1 := circleRep_neg hab
  have h2 := circleRep_neg hbc
  have h3 := circleRep_neg hca
  rw [neg_sub] at h1 h2 h3
  rw [cyclicOrder, cyclicOrder, h1, h2, h3]
  ring

/-- The arcs from each of three points to the next one add up to a whole number of turns. -/
private theorem exists_int_cyclicOrder (a b c : AddCircle (1 : ℝ)) :
    ∃ n : ℤ, cyclicOrder a b c = n - 3 / 2 := by
  have h : ((circleRep (b - a) + circleRep (c - b) + circleRep (a - c) : ℝ) :
      AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_add, AddCircle.coe_add, coe_circleRep, coe_circleRep, coe_circleRep]
    abel
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h
  exact ⟨n, by rw [cyclicOrder, ← hn, zsmul_eq_mul, mul_one]⟩

/-- The cyclic order does not change when the differences of the points change by at most `1 / 10`,
and are more than `1 / 10` before and after. -/
private theorem cyclicOrder_congr {a b c a' b' c' : AddCircle (1 : ℝ)}
    (h1 : 1 / 10 < ‖b - a‖) (h2 : 1 / 10 < ‖c - b‖) (h3 : 1 / 10 < ‖a - c‖)
    (h1' : 1 / 10 < ‖b' - a'‖) (h2' : 1 / 10 < ‖c' - b'‖) (h3' : 1 / 10 < ‖a' - c'‖)
    (d1 : ‖(b' - a') - (b - a)‖ ≤ 1 / 10) (d2 : ‖(c' - b') - (c - b)‖ ≤ 1 / 10)
    (d3 : ‖(a' - c') - (a - c)‖ ≤ 1 / 10) : cyclicOrder a' b' c' = cyclicOrder a b c := by
  have e1 := abs_le.1 (abs_circleRep_sub_le h1 h1' d1)
  have e2 := abs_le.1 (abs_circleRep_sub_le h2 h2' d2)
  have e3 := abs_le.1 (abs_circleRep_sub_le h3 h3' d3)
  obtain ⟨n, hn⟩ := exists_int_cyclicOrder a b c
  obtain ⟨m, hm⟩ := exists_int_cyclicOrder a' b' c'
  have h : |((m - n : ℤ) : ℝ)| < 1 := by
    rw [Int.cast_sub, abs_lt]
    rw [cyclicOrder] at hn hm
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  rw [← Int.cast_abs] at h
  have : m - n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h)
  rw [hn, hm, sub_eq_zero.1 this]

/-! ### Three rigid spheres of diameter `0.51` in the unit square -/

/-- In a configuration without overlap, two spheres of diameter `0.51` in the periodic unit square
differ in each coordinate by more than `1 / 10`: the squares of the two differences are at most
`1 / 4`, and their sum is at least `0.2601`. -/
private theorem lt_norm_sub {x : Configuration 2 3 1} (h : NoOverlap (51 / 100) x) {i j : Fin 3}
    (hij : i ≠ j) (k : Fin 2) : 1 / 10 < ‖x i k - x j k‖ := by
  have h1 := h i j hij
  rw [minDist, Real.le_sqrt (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two] at h1
  have hb : ∀ l, ‖x i l - x j l‖ ^ 2 ≤ 1 / 4 := fun l ↦ by
    have := AddCircle.norm_le_half_period 1 one_ne_zero (x := x i l - x j l)
    rw [abs_one] at this
    nlinarith [norm_nonneg (x i l - x j l)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have h0 := hb 0
  have h2 := hb 1
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- The product of the cyclic orders of the two coordinates of three particles. -/
private noncomputable def orientation (x : Configuration 2 3 1) : ℝ :=
  cyclicOrder (x 0 0) (x 1 0) (x 2 0) * cyclicOrder (x 0 1) (x 1 1) (x 2 1)

/-- Interchanges of the spheres do not change the orientation, since they change the signs of both
cyclic orders. -/
private theorem orientation_comp_perm {x : Configuration 2 3 1} (h : NoOverlap (51 / 100) x)
    (σ : Equiv.Perm (Fin 3)) : orientation (x ∘ σ) = orientation x := by
  have hd : ∀ i j, i ≠ j → ∀ k, 0 < ‖x i k - x j k‖ := fun i j hij k ↦
    lt_trans (by norm_num) (lt_norm_sub h hij k)
  have hs : ∀ i j l, i ≠ j → j ≠ l → l ≠ i → ∀ k,
      cyclicOrder (x j k) (x i k) (x l k) = -cyclicOrder (x i k) (x j k) (x l k) :=
    fun i j l hij hjl hli k ↦
      cyclicOrder_swap (hd j i hij.symm k) (hd l j hjl.symm k) (hd i l hli.symm k)
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have h20 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
  simp only [orientation, Function.comp_apply]
  have hr : ∀ i j l k, cyclicOrder (x j k) (x l k) (x i k) = cyclicOrder (x i k) (x j k) (x l k) :=
    fun i j l k ↦ cyclicOrder_rotate _ _ _
  have hs' := hs 0 1 2 (by decide) (by decide) (by decide)
  generalize σ 0 = i at *
  generalize σ 1 = j at *
  generalize σ 2 = l at *
  fin_cases i <;> fin_cases j <;> try exact absurd rfl h01
  all_goals fin_cases l <;> try first | exact absurd rfl h12 | exact absurd rfl h20
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [hr 1 0 2, hr 1 0 2, hs', hs', neg_mul_neg]
  · rw [hs', hs', neg_mul_neg]
  · rw [hr 0 1 2, hr 0 1 2]
  · rw [← hr 2 0 1, ← hr 2 0 1]
  · rw [← hr 2 1 0, ← hr 2 1 0, hs', hs', neg_mul_neg]

/-- The orientation does not change when each coordinate of each sphere changes its difference to
the others by at most `1 / 10`. -/
private theorem orientation_congr {x y : Configuration 2 3 1} (hx : NoOverlap (51 / 100) x)
    (hy : NoOverlap (51 / 100) y)
    (h : ∀ i j, i ≠ j → ∀ k, ‖(y i k - y j k) - (x i k - x j k)‖ ≤ 1 / 10) :
    orientation y = orientation x := by
  have hc : ∀ k, cyclicOrder (y 0 k) (y 1 k) (y 2 k) = cyclicOrder (x 0 k) (x 1 k) (x 2 k) :=
    fun k ↦ cyclicOrder_congr
      (lt_norm_sub hx (by decide) k) (lt_norm_sub hx (by decide) k) (lt_norm_sub hx (by decide) k)
      (lt_norm_sub hy (by decide) k) (lt_norm_sub hy (by decide) k) (lt_norm_sub hy (by decide) k)
      (h _ _ (by decide) k) (h _ _ (by decide) k) (h _ _ (by decide) k)
  rw [orientation, orientation, hc, hc]

/-- The moves do not change the orientation, since a coordinate of a sphere changes by at most
`1 / 10`. -/
private theorem orientation_rigidRun {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1 / 10)
    {x₀ : Configuration 2 3 1} (h₀ : NoOverlap (51 / 100) x₀) {ξ : ℕ → Fin 2 → ℝ}
    (hξ : ∀ m k, |ξ m k| ≤ 1) (n : ℕ) :
    orientation (rigidRun (51 / 100) α x₀ ξ n) = orientation x₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rigidRun]
    split_ifs with h
    · rw [← ih]
      refine orientation_congr (noOverlap_rigidRun h₀ ξ n) h fun i j hij k ↦ ?_
      have hs : ‖((α * ξ n k : ℝ) : AddCircle (1 : ℝ))‖ ≤ 1 / 10 := by
        refine (norm_coe_le_abs _).trans ?_
        rw [abs_mul, abs_of_nonneg hα]
        exact (mul_le_of_le_one_right hα (hξ n k)).trans hα'
      generalize Fin.ofNat 3 n = m
      generalize rigidRun (51 / 100) α x₀ ξ n = x
      by_cases hi : i = m
      · subst hi
        rw [displaced, Function.update_self, Function.update_of_ne hij.symm]
        convert hs using 2
        abel
      · by_cases hj : j = m
        · subst hj
          rw [displaced, Function.update_self, Function.update_of_ne hij, ← norm_neg]
          convert hs using 2
          abel
        · rw [displaced, Function.update_of_ne hi, Function.update_of_ne hj, sub_self, norm_zero]
          norm_num
    · exact ih

/-- For two points of the plane whose coordinates differ by at most `1 / 2`, the minimum distance in
the periodic unit square is the distance in the plane; it is greater than `0.51` if this is. -/
private theorem lt_minDist_coe {a b : Fin 2 → ℝ} (h0 : |a 0 - b 0| ≤ 1 / 2)
    (h1 : |a 1 - b 1| ≤ 1 / 2) (h : (51 / 100) ^ 2 < (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) :
    51 / 100 < minDist (fun k ↦ (a k : AddCircle (1 : ℝ))) (fun k ↦ (b k : AddCircle (1 : ℝ))) := by
  rw [minDist, Real.lt_sqrt (by norm_num), Fin.sum_univ_two, ← AddCircle.coe_sub,
    ← AddCircle.coe_sub, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using h0),
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using h1), sq_abs, sq_abs]
  exact h

/-- The three spheres at `(0, 0)`, `(1 / 2, 13 s / 100)` and `(13 / 100, s / 2)`; those for `s = -1`
are the mirror images of those for `s = 1`. -/
private noncomputable def threeSpheres (s : ℝ) : Configuration 2 3 1 :=
  fun i k ↦ ((!![0, 0; 1 / 2, 13 / 100 * s; 13 / 100, 1 / 2 * s] i k : ℝ) : AddCircle (1 : ℝ))

/-- The distances of the three spheres are greater than `0.51`. -/
private theorem lt_minDist_threeSpheres {s : ℝ} (hs : s = 1 ∨ s = -1) {i j : Fin 3} (hij : i ≠ j) :
    51 / 100 < minDist (threeSpheres s i) (threeSpheres s j) := by
  rcases hs with rfl | rfl <;> refine lt_minDist_coe ?_ ?_ ?_ <;> fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | norm_num [abs_le]

/-- The three spheres go around the circle in opposite directions in the two coordinates. -/
private theorem orientation_threeSpheres_one : orientation (threeSpheres 1) = -(1 / 4) := by
  simp only [orientation, cyclicOrder, threeSpheres, ← AddCircle.coe_sub, Matrix.of_apply,
    Matrix.cons_val]
  rw [circleRep_coe, circleRep_coe_of_neg, circleRep_coe_of_neg, circleRep_coe, circleRep_coe,
    circleRep_coe_of_neg] <;> norm_num

/-- The mirror images of the three spheres go around in the same direction in both coordinates. -/
private theorem orientation_threeSpheres_neg_one : orientation (threeSpheres (-1)) = 1 / 4 := by
  simp only [orientation, cyclicOrder, threeSpheres, ← AddCircle.coe_sub, Matrix.of_apply,
    Matrix.cons_val]
  rw [circleRep_coe, circleRep_coe_of_neg, circleRep_coe_of_neg, circleRep_coe_of_neg,
    circleRep_coe_of_neg, circleRep_coe] <;> norm_num

/-- **The method is not ergodic for all rigid spheres** (`II:reach-rigid`). For three spheres of
diameter `0.51` in the periodic unit square, and a maximum displacement of at most `0.1`, there are
a configuration and an open set of configurations without overlap which the method never reaches
from it, even if configurations that differ by an interchange of the spheres are the same. Any two
of the spheres differ in each coordinate by more than `0.1`, so the cyclic orders of the three
coordinates in the two directions never change. -/
theorem rigid_not_ergodic {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1 / 10) :
    ∃ x₀ : Configuration 2 3 1, NoOverlap (51 / 100) x₀ ∧
      ∃ U : Set (Configuration 2 3 1), IsOpen U ∧ U.Nonempty ∧ (∀ x ∈ U, NoOverlap (51 / 100) x) ∧
        ∀ (σ : Equiv.Perm (Fin 3)) (ξ : ℕ → Fin 2 → ℝ), (∀ m k, |ξ m k| ≤ 1) →
          ∀ n, rigidRun (51 / 100) α x₀ ξ n ∘ σ ∉ U := by
  have h1 : NoOverlap (51 / 100) (threeSpheres 1) := fun i j hij ↦
    (lt_minDist_threeSpheres (Or.inl rfl) hij).le
  have h2 : NoOverlap (51 / 100) (threeSpheres (-1)) := fun i j hij ↦
    (lt_minDist_threeSpheres (Or.inr rfl) hij).le
  refine ⟨threeSpheres 1, h1, {x | (∀ i j, i ≠ j → 51 / 100 < minDist (x i) (x j)) ∧
    ∀ i k, ‖x i k - threeSpheres (-1) i k‖ < 1 / 20}, ?_, ?_, ?_, ?_⟩
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsOpen.inter ?_ ?_
    · refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const ?_
      unfold minDist
      fun_prop
    · exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun k ↦
        isOpen_lt (by fun_prop) continuous_const
  · exact ⟨threeSpheres (-1), fun i j hij ↦ lt_minDist_threeSpheres (Or.inr rfl) hij,
      fun i k ↦ by rw [sub_self, norm_zero]; norm_num⟩
  · exact fun x hx i j hij ↦ (hx.1 i j hij).le
  · intro σ ξ hξ n hU
    have hx := noOverlap_rigidRun (α := α) h1 ξ n
    have e1 := orientation_rigidRun hα hα' h1 hξ n
    rw [← orientation_comp_perm hx σ, orientation_threeSpheres_one,
      orientation_congr h2 (fun i j hij ↦ (hU.1 i j hij).le) fun i j _ k ↦ ?_,
      orientation_threeSpheres_neg_one] at e1
    · norm_num at e1
    · have hi := hU.2 i k
      have hj := hU.2 j k
      rw [sub_sub_sub_comm]
      exact (norm_sub_le _ _).trans (by linarith)

end Metropolis1953
