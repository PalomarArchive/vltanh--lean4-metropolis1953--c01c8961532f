module

public import Metropolis1953.Defs

/-! # Section II: the proof that the method chooses configurations with the canonical probability

For simplicity the paper supposes that a system has a finite number of states (p. 7). An ensemble of
systems is moved; `ν r` is the number of systems in the state `r`, and `P r s` the a priori
probability that a move carries a system from `r` to `s`. -/

@[expose] public section

namespace Metropolis1953

open Finset Filter Topology

variable {S : Type*} [Fintype S] [DecidableEq S] {E : S → ℝ} {kT : ℝ}

omit [Fintype S] [DecidableEq S] in
private lemma allowed_of_le {r s : S} (h : E s ≤ E r) : allowed E kT r s = 1 := ite_eq_left h

omit [Fintype S] [DecidableEq S] in
/-- The chance that a move is allowed, for a move that does not decrease the energy. -/
private lemma allowed_of_ge {r s : S} (h : E r ≤ E s) :
    allowed E kT r s = Real.exp (-(E s - E r) / kT) := by
  unfold allowed
  split_ifs with h'
  · simp [le_antisymm h' h]
  · rfl

omit [Fintype S] [DecidableEq S] in
private lemma allowed_le_one (hkT : 0 ≤ kT) (r s : S) : allowed E kT r s ≤ 1 := by
  unfold allowed
  split_ifs with h
  · exact le_rfl
  · exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hkT)

private lemma transition_of_ne {P : Matrix S S ℝ} {r s : S} (h : r ≠ s) :
    transition E kT P r s = P r s * allowed E kT r s := by
  simp [transition, h]

omit [Fintype S] [DecidableEq S] in
/-- The canonical weights balance the chances that a move is allowed. -/
private lemma exp_mul_allowed (r s : S) :
    Real.exp (-E r / kT) * allowed E kT r s = Real.exp (-E s / kT) * allowed E kT s r := by
  rcases le_total (E r) (E s) with h | h
  · rw [allowed_of_ge h, allowed_of_le h, ← Real.exp_add, mul_one]
    congr 1
    ring
  · rw [allowed_of_le h, allowed_of_ge h, ← Real.exp_add, mul_one]
    congr 1
    ring

/-- **Equation (5)** (`eq:5`), p. 8: for two states with `E s ≤ E r`, the net number of systems that
move from `s` to `r` is `P_rs (ν_s exp (-(E_r - E_s) / kT) - ν_r)`. -/
theorem equation5 {P : Matrix S S ℝ} {r s : S} (hrs : r ≠ s) (hP : P r s = P s r) (hE : E s ≤ E r)
    (ν : S → ℝ) :
    ν s * transition E kT P s r - ν r * transition E kT P r s =
      P r s * (ν s * Real.exp (-(E r - E s) / kT) - ν r) := by
  rw [transition_of_ne hrs, transition_of_ne hrs.symm, allowed_of_le hE, allowed_of_ge hE, ← hP]
  ring

/-- **Equation (6)** (`eq:6`), p. 8: between any two states `r` and `s`, if a
move can carry a system from one to the other and `ν_r / ν_s > exp (-E_r / kT) / exp (-E_s / kT)`,
on the average more systems move from `r` to `s` than from `s` to `r`. -/
theorem equation6 {P : Matrix S S ℝ} {r s : S} (hP : P r s = P s r) (hpos : 0 < P r s)
    {ν : S → ℝ} (hν : 0 < ν s)
    (h : Real.exp (-E r / kT) / Real.exp (-E s / kT) < ν r / ν s) :
    ν s * transition E kT P s r < ν r * transition E kT P r s := by
  have hrs : r ≠ s := by
    rintro rfl
    rw [div_self (Real.exp_pos _).ne', div_self hν.ne'] at h
    exact lt_irrefl _ h
  rw [← Real.exp_sub, lt_div_iff₀ hν] at h
  rcases le_total (E s) (E r) with hE | hE
  · have h5 := equation5 (kT := kT) hrs hP hE ν
    have h1 : -E r / kT - -E s / kT = -(E r - E s) / kT := by ring
    rw [h1] at h
    nlinarith [mul_pos hpos (sub_pos.2 h)]
  · have h5 := equation5 (kT := kT) hrs.symm hP.symm hE ν
    have h1 : Real.exp (-(E s - E r) / kT) * Real.exp (-E r / kT - -E s / kT) = 1 := by
      rw [← Real.exp_add, ← Real.exp_zero]
      congr 1
      ring
    have h2 := mul_lt_mul_of_pos_left h (Real.exp_pos (-(E s - E r) / kT))
    rw [← mul_assoc, h1, one_mul] at h2
    nlinarith [mul_pos (hP ▸ hpos) (sub_pos.2 h2)]

/-- The canonical ensemble is stationary: the same number of systems moves in both directions
between any two states (`II:balance`). -/
theorem canonical_balance {P : Matrix S S ℝ} (hP : P.IsSymm) (r s : S) :
    Real.exp (-E s / kT) * transition E kT P s r =
      Real.exp (-E r / kT) * transition E kT P r s := by
  rcases eq_or_ne r s with rfl | hrs
  · rfl
  rw [transition_of_ne hrs, transition_of_ne hrs.symm, hP.apply r s, mul_left_comm,
    exp_mul_allowed s r, mul_left_comm]

private lemma transition_nonneg (hkT : 0 ≤ kT) {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (r s : S) : 0 ≤ transition E kT P r s := by
  have h : ∀ t, 0 ≤ P r t := fun t ↦ Matrix.nonneg_of_mem_rowStochastic hP
  have h1 : 0 ≤ allowed E kT r s := by
    unfold allowed
    split_ifs
    exacts [zero_le_one, (Real.exp_pos _).le]
  have h2 : 0 ≤ ∑ t, P r t * (1 - allowed E kT r t) :=
    sum_nonneg fun t _ ↦ mul_nonneg (h t) (sub_nonneg.2 (allowed_le_one hkT r t))
  rw [transition, Matrix.of_apply]
  split_ifs
  · exact add_nonneg (mul_nonneg (h s) h1) h2
  · simpa using mul_nonneg (h s) h1

private lemma transition_pos (hkT : 0 ≤ kT) {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {r s : S} (hpos : 0 < P r s) :
    0 < transition E kT P r s := by
  have h1 : 0 < allowed E kT r s := by
    unfold allowed
    split_ifs
    exacts [zero_lt_one, Real.exp_pos _]
  have h2 : 0 ≤ ∑ t, P r t * (1 - allowed E kT r t) := sum_nonneg fun t _ ↦
    mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hP) (sub_nonneg.2 (allowed_le_one hkT r t))
  rw [transition, Matrix.of_apply]
  split_ifs
  · exact add_pos_of_pos_of_nonneg (mul_pos hpos h1) h2
  · simpa using mul_pos hpos h1

private lemma sum_transition {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (r : S) :
    ∑ s, transition E kT P r s = 1 := by
  simp only [transition, Matrix.of_apply, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [← sum_add_distrib]
  exact (sum_congr rfl fun s _ ↦ by ring).trans (Matrix.sum_row_of_mem_rowStochastic hP r)

/-- The square of the distance of an ensemble from zero, in which the state `s` has the weight
`1 / w s`. -/
private noncomputable def deviation (w x : S → ℝ) : ℝ := ∑ s, x s ^ 2 / w s

omit [DecidableEq S] in
private lemma deviation_nonneg {w : S → ℝ} (hw : ∀ s, 0 < w s) (x : S → ℝ) : 0 ≤ deviation w x :=
  sum_nonneg fun s _ ↦ div_nonneg (sq_nonneg _) (hw s).le

omit [DecidableEq S] in
/-- One move decreases the deviation by the sum over `s`, with the weights `w s`, of the variance of
the ratio `x r / w r` when a move from `s` leads to `r`. -/
private lemma deviation_vecMul {M : Matrix S S ℝ} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    (hM : ∀ r, ∑ s, M r s = 1) (hbal : ∀ r s, w r * M r s = w s * M s r) (x : S → ℝ) :
    deviation w (Matrix.vecMul x M) +
        ∑ s, w s * ∑ r, M s r * (x r / w r - Matrix.vecMul x M s / w s) ^ 2 =
      deviation w x := by
  have hg : ∀ s, Matrix.vecMul x M s / w s = ∑ r, M s r * (x r / w r) := fun s ↦ by
    rw [Matrix.vecMul, dotProduct, sum_div]
    refine sum_congr rfl fun r _ ↦ ?_
    have h1 := (hw r).ne'
    have h2 := (hw s).ne'
    field_simp
    linear_combination x r * hbal r s
  have h1 : ∀ s, ∑ r, M s r * (x r / w r - Matrix.vecMul x M s / w s) ^ 2 =
      ∑ r, M s r * (x r / w r) ^ 2 - (Matrix.vecMul x M s / w s) ^ 2 := fun s ↦ by
    have h : ∀ r, M s r * (x r / w r - Matrix.vecMul x M s / w s) ^ 2 =
        M s r * (x r / w r) ^ 2 - 2 * (Matrix.vecMul x M s / w s) * (M s r * (x r / w r)) +
          (Matrix.vecMul x M s / w s) ^ 2 * M s r := fun r ↦ by ring
    simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hM, ← hg]
    ring
  have h2 : ∑ s, w s * ∑ r, M s r * (x r / w r) ^ 2 = deviation w x := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ ↦ ?_
    have h : ∀ s, w s * (M s r * (x r / w r) ^ 2) = w r * (x r / w r) ^ 2 * M r s := fun s ↦ by
      rw [← mul_assoc, ← hbal r s]
      ring
    simp only [h, ← mul_sum, hM]
    have := (hw r).ne'
    field_simp
  simp only [h1, mul_sub, sum_sub_distrib, h2]
  have h3 : ∑ s, w s * (Matrix.vecMul x M s / w s) ^ 2 = deviation w (Matrix.vecMul x M) :=
    sum_congr rfl fun s _ ↦ by
      have := (hw s).ne'
      field_simp
  rw [h3]
  ring

omit [DecidableEq S] in
/-- A move does not increase the deviation. -/
private lemma deviation_vecMul_le {M : Matrix S S ℝ} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    (hM₀ : ∀ r s, 0 ≤ M r s) (hM : ∀ r, ∑ s, M r s = 1) (hbal : ∀ r s, w r * M r s = w s * M s r)
    (x : S → ℝ) : deviation w (Matrix.vecMul x M) ≤ deviation w x := by
  rw [← deviation_vecMul hw hM hbal x]
  exact le_add_of_nonneg_right (sum_nonneg fun s _ ↦ mul_nonneg (hw s).le
    (sum_nonneg fun r _ ↦ mul_nonneg (hM₀ s r) (sq_nonneg _)))

omit [DecidableEq S] in
/-- When a move does not decrease the deviation, it does not change the ensemble, and the ratios
`x r / w r` are equal for two states between which it can carry a system. -/
private lemma eq_of_deviation_vecMul_eq {M : Matrix S S ℝ} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    (hM₀ : ∀ r s, 0 ≤ M r s) (hM : ∀ r, ∑ s, M r s = 1) (hbal : ∀ r s, w r * M r s = w s * M s r)
    (hstay : ∀ r, 0 < M r r) {x : S → ℝ}
    (h : deviation w (Matrix.vecMul x M) = deviation w x) :
    Matrix.vecMul x M = x ∧ ∀ s r, 0 < M s r → x r / w r = x s / w s := by
  have h1 : ∀ s ∈ univ, 0 ≤ w s * ∑ r, M s r * (x r / w r - Matrix.vecMul x M s / w s) ^ 2 :=
    fun s _ ↦ mul_nonneg (hw s).le (sum_nonneg fun r _ ↦ mul_nonneg (hM₀ s r) (sq_nonneg _))
  have h2 : ∀ s r, 0 < M s r → x r / w r = Matrix.vecMul x M s / w s := fun s r hr ↦ by
    have h3 := deviation_vecMul hw hM hbal x
    have h4 := (sum_eq_zero_iff_of_nonneg h1).1 (by linarith) s (mem_univ s)
    have h5 := (sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_nonneg (hM₀ s r) (sq_nonneg _)).1
      ((mul_eq_zero.1 h4).resolve_left (hw s).ne') r (mem_univ r)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h5).resolve_left hr.ne'))
  refine ⟨funext fun s ↦ ?_, fun s r hr ↦ (h2 s r hr).trans (h2 s s (hstay s)).symm⟩
  exact ((div_left_inj₀ (hw s).ne').1 (h2 s s (hstay s))).symm

variable {N : ℕ} [NeZero N]

private lemma ensemble_sub (P : Fin N → Matrix S S ℝ) (ν ν' : S → ℝ) (n : ℕ) :
    ensemble E kT P (ν - ν') n = ensemble E kT P ν n - ensemble E kT P ν' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ensemble, ih, Matrix.sub_vecMul]

private lemma ensemble_smul (P : Fin N → Matrix S S ℝ) (a : ℝ) (ν : S → ℝ) (n : ℕ) :
    ensemble E kT P (a • ν) n = a • ensemble E kT P ν n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ensemble, ih, Matrix.smul_vecMul]

private lemma continuous_ensemble (P : Fin N → Matrix S S ℝ) (n : ℕ) :
    Continuous fun ν ↦ ensemble E kT P ν n := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact ih.matrix_vecMul continuous_const

/-- After a cycle of the `N` particles the moves begin again with the first one. -/
private lemma ensemble_add (P : Fin N → Matrix S S ℝ) (ν : S → ℝ) (n : ℕ) :
    ensemble E kT P ν (N + n) = ensemble E kT P (ensemble E kT P ν N) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : Fin.ofNat N (N + n) = Fin.ofNat N n := Fin.ext (by simp)
    rw [← add_assoc, ensemble, ensemble, ih, h]

private lemma sum_ensemble {P : Fin N → Matrix S S ℝ} (hP : ∀ i, P i ∈ Matrix.rowStochastic ℝ S)
    (ν : S → ℝ) (n : ℕ) : ∑ s, ensemble E kT P ν n s = ∑ s, ν s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ensemble, Matrix.vecMul, dotProduct]
    rw [sum_comm]
    simp only [← mul_sum, sum_transition (hP _), mul_one, ih]

private lemma ensemble_canonical {P : Fin N → Matrix S S ℝ}
    (hP : ∀ i, P i ∈ Matrix.rowStochastic ℝ S) (hsymm : ∀ i, (P i).IsSymm) (n : ℕ) :
    ensemble E kT P (fun s ↦ Real.exp (-E s / kT)) n = fun s ↦ Real.exp (-E s / kT) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    simp only [ensemble, ih, Matrix.vecMul, dotProduct]
    simp only [← canonical_balance (hsymm _) _ s, ← mul_sum, sum_transition (hP _), mul_one]

/-- A cycle of the `N` particles reduces the deviation of an ensemble of total `0` by a constant
factor `q < 1`: the ensembles of total `0` and deviation `1` form a compact set, and a deviation
that did not decrease would make the ratios `x s / w s` equal along the moves, hence equal for all
states by the ergodicity. -/
private lemma exists_cycle_contraction (hkT : 0 < kT) {P : Fin N → Matrix S S ℝ}
    (hP : ∀ i, P i ∈ Matrix.rowStochastic ℝ S) (hsymm : ∀ i, (P i).IsSymm)
    (hstay : ∀ i r, 0 < P i r r)
    (hergodic : ∀ r s, Relation.ReflTransGen (fun r s ↦ ∃ i, 0 < P i r s) r s) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x : S → ℝ, ∑ s, x s = 0 →
      deviation (fun s ↦ Real.exp (-E s / kT)) (ensemble E kT P x N) ≤
        q * deviation (fun s ↦ Real.exp (-E s / kT)) x := by
  set w : S → ℝ := fun s ↦ Real.exp (-E s / kT) with hw_def
  have hw : ∀ s, 0 < w s := fun s ↦ Real.exp_pos _
  have hanti : ∀ x : S → ℝ, Antitone fun n ↦ deviation w (ensemble E kT P x n) := fun x ↦
    antitone_nat_of_succ_le fun n ↦ deviation_vecMul_le hw (transition_nonneg hkT.le (hP _))
      (sum_transition (hP _)) (fun r s ↦ (canonical_balance (hsymm _) r s).symm) _
  -- the deviation decreases strictly for an ensemble of total `0` that is not zero
  have hstrict : ∀ x : S → ℝ, ∑ s, x s = 0 → x ≠ 0 →
      deviation w (ensemble E kT P x N) < deviation w x := by
    intro x hx hx0
    refine lt_of_le_of_ne (hanti x (Nat.zero_le N)) fun heq ↦ hx0 ?_
    have hconst : ∀ n ≤ N, deviation w (ensemble E kT P x n) = deviation w x := fun n hn ↦
      le_antisymm (hanti x (Nat.zero_le n)) (heq ▸ hanti x hn)
    have hfix : ∀ n ≤ N, ensemble E kT P x n = x := by
      intro n
      induction n with
      | zero => exact fun _ ↦ rfl
      | succ n ih =>
        intro hn
        have h := hconst (n + 1) hn
        rw [ensemble, ih (by omega)] at h ⊢
        exact (eq_of_deviation_vecMul_eq hw (transition_nonneg hkT.le (hP _))
          (sum_transition (hP _)) (fun r s ↦ (canonical_balance (hsymm _) r s).symm)
          (fun r ↦ transition_pos hkT.le (hP _) (hstay _ r)) h).1
    have hedge : ∀ r s, (∃ i, 0 < P i r s) → x r / w r = x s / w s := by
      rintro r s ⟨i, hi⟩
      have h := hconst (i + 1) i.isLt
      rw [ensemble, hfix i i.isLt.le, show Fin.ofNat N i = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
        at h
      exact ((eq_of_deviation_vecMul_eq hw (transition_nonneg hkT.le (hP i))
        (sum_transition (hP i)) (fun r s ↦ (canonical_balance (hsymm i) r s).symm)
        (fun r ↦ transition_pos hkT.le (hP i) (hstay i r)) h).2 r s
        (transition_pos hkT.le (hP i) hi)).symm
    have hratio : ∀ r s, x r / w r = x s / w s := fun r s ↦ by
      induction hergodic r s with
      | refl => rfl
      | tail _ h ih => exact ih.trans (hedge _ _ h)
    funext r
    have h : (x r / w r) * ∑ s, w s = 0 := by
      rw [mul_sum, ← hx]
      exact sum_congr rfl fun s _ ↦ by rw [hratio r s, div_mul_cancel₀ _ (hw s).ne']
    exact (div_eq_zero_iff.1 ((mul_eq_zero.1 h).resolve_right
      (sum_pos (fun s _ ↦ hw s) ⟨r, mem_univ r⟩).ne')).resolve_right (hw r).ne'
  have hcont : Continuous (deviation w) := by
    unfold deviation
    fun_prop
  have hsmul : ∀ (a : ℝ) x, deviation w (a • x) = a ^ 2 * deviation w x := fun a x ↦ by
    simp only [deviation, mul_sum, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun s _ ↦ by ring
  -- the ensembles of total `0` and deviation `1`
  let K : Set (S → ℝ) := {x | ∑ s, x s = 0 ∧ deviation w x = 1}
  have hKcomp : IsCompact K := by
    refine (isCompact_univ_pi fun s ↦ isCompact_Icc (a := -√(w s)) (b := √(w s))).of_isClosed_subset
      ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq hcont continuous_const)) ?_
    rintro x ⟨-, hx⟩ s -
    have h : x s ^ 2 / w s ≤ 1 := hx ▸ single_le_sum (f := fun s ↦ x s ^ 2 / w s)
      (fun s _ ↦ div_nonneg (sq_nonneg _) (hw s).le) (mem_univ s)
    rw [div_le_one (hw s)] at h
    exact abs_le.1 (Real.abs_le_sqrt h)
  have hpos : ∀ x : S → ℝ, x ≠ 0 → 0 < deviation w x := fun x hx ↦ by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hx
    exact sum_pos' (fun s _ ↦ div_nonneg (sq_nonneg _) (hw s).le)
      ⟨s, mem_univ s, div_pos (sq_pos_iff.2 hs) (hw s)⟩
  obtain ⟨q, hq0, hq1, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ x ∈ K, deviation w (ensemble E kT P x N) ≤ q := by
    rcases K.eq_empty_or_nonempty with hK | hK
    · exact ⟨0, le_rfl, one_pos, fun x hx ↦ by simp [hK] at hx⟩
    obtain ⟨x, hx, hmax⟩ := hKcomp.exists_isMaxOn hK
      (hcont.comp (continuous_ensemble (E := E) (kT := kT) P N)).continuousOn
    refine ⟨_, deviation_nonneg hw _, ?_, fun y hy ↦ hmax hy⟩
    refine (hstrict x hx.1 ?_).trans_eq hx.2
    rintro rfl
    simpa [deviation] using hx.2
  refine ⟨q, hq0, hq1, fun x hx ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · have h := ensemble_smul (E := E) (kT := kT) P 0 0 N
    rw [zero_smul, zero_smul] at h
    rw [h]
    simp [deviation]
  have hd := hpos x hx0
  set a : ℝ := (√(deviation w x))⁻¹ with ha
  have ha2 : a ^ 2 = (deviation w x)⁻¹ := by rw [ha, inv_pow, Real.sq_sqrt hd.le]
  have hmem : a • x ∈ K := ⟨by simp [← mul_sum, hx], by rw [hsmul, ha2, inv_mul_cancel₀ hd.ne']⟩
  have h := hq _ hmem
  rwa [ensemble_smul, hsmul, ha2, inv_mul_le_iff₀ hd, mul_comm] at h

/-- **The ensemble approaches the canonical distribution** (`II:canonical`), pp. 7 and 8. The a
priori probabilities are symmetric, a system can stay in its state, and the method is ergodic: every
state can be reached from every other one. Then the number of systems in the state `s` tends to the
total number times `exp (-E_s / kT) / ∑ exp (-E_t / kT)`, whatever the ensemble was at first.

Departure from the paper: it deduces the limit from equation (6) and the ergodicity alone, which do
not give it (`canonical_limit_needs_stay`). The proof here measures the deviation of an ensemble `ν`
from the canonical one, `c w_s` with `w_s = exp (-E_s / kT)`, by the sum of `(ν_s - c w_s)² / w_s`.
Because the canonical ensemble is balanced between any two states, no move increases this sum, and a
cycle of the moves of all particles leaves it unchanged only if the ratios `ν_s / w_s` are equal for
any two states between which a move is possible, hence for all states. -/
theorem canonical_limit (hkT : 0 < kT) {P : Fin N → Matrix S S ℝ}
    (hP : ∀ i, P i ∈ Matrix.rowStochastic ℝ S) (hsymm : ∀ i, (P i).IsSymm)
    (hstay : ∀ i r, 0 < P i r r)
    (hergodic : ∀ r s, Relation.ReflTransGen (fun r s ↦ ∃ i, 0 < P i r s) r s)
    (ν₀ : S → ℝ) (s : S) :
    Tendsto (fun n ↦ ensemble E kT P ν₀ n s) atTop
      (𝓝 ((∑ t, ν₀ t) * (Real.exp (-E s / kT) / ∑ t, Real.exp (-E t / kT)))) := by
  obtain ⟨q, hq0, hq1, hq⟩ := exists_cycle_contraction (E := E) hkT hP hsymm hstay hergodic
  set w : S → ℝ := fun s ↦ Real.exp (-E s / kT) with hw_def
  have hw : ∀ s, 0 < w s := fun s ↦ Real.exp_pos _
  have hW : 0 < ∑ t, w t := sum_pos (fun s _ ↦ hw s) ⟨s, mem_univ s⟩
  set c : ℝ := (∑ t, ν₀ t) / ∑ t, w t with hc
  set x : S → ℝ := ν₀ - c • w with hx_def
  have hx : ∑ s, x s = 0 := by
    simp only [hx_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum]
    rw [hc, div_mul_cancel₀ _ hW.ne', sub_self]
  have hens : ∀ n, ensemble E kT P x n = ensemble E kT P ν₀ n - c • w := fun n ↦ by
    rw [hx_def, ensemble_sub, ensemble_smul, hw_def, ensemble_canonical hP hsymm]
  have hanti : Antitone fun n ↦ deviation w (ensemble E kT P x n) := antitone_nat_of_succ_le fun n ↦
    deviation_vecMul_le hw (transition_nonneg hkT.le (hP _)) (sum_transition (hP _))
      (fun r s ↦ (canonical_balance (hsymm _) r s).symm) _
  -- after `k` cycles
  have hcycle : ∀ (k : ℕ) (y : S → ℝ), ∑ s, y s = 0 →
      deviation w (ensemble E kT P y (N * k)) ≤ q ^ k * deviation w y := by
    intro k
    induction k with
    | zero => intro y _; simp [ensemble]
    | succ k ih =>
      intro y hy
      rw [Nat.mul_succ, add_comm, ensemble_add]
      refine (ih _ ((sum_ensemble hP y N).trans hy)).trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hq y hy) (pow_nonneg hq0 k)
  have hlim : Tendsto (fun n ↦ deviation w (ensemble E kT P x n)) atTop (𝓝 0) := by
    refine (tendsto_iff_tendsto_subseq_of_antitone hanti
      (tendsto_id.const_mul_atTop' (NeZero.pos N))).2 ?_
    refine squeeze_zero (fun k ↦ deviation_nonneg hw _) (fun k ↦ hcycle k x hx) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (deviation w x)
  have hs : Tendsto (fun n ↦ (ensemble E kT P ν₀ n s - c * w s) ^ 2) atTop (𝓝 0) := by
    have h := hlim.const_mul (w s)
    rw [mul_zero] at h
    refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) h
    have h1 : ensemble E kT P x n s ^ 2 / w s ≤ deviation w (ensemble E kT P x n) :=
      single_le_sum (f := fun s ↦ ensemble E kT P x n s ^ 2 / w s)
        (fun s _ ↦ div_nonneg (sq_nonneg _) (hw s).le) (mem_univ s)
    rw [div_le_iff₀' (hw s), hens n] at h1
    simpa [hens n] using h1
  have hs' : Tendsto (fun n ↦ ensemble E kT P ν₀ n s - c * w s) atTop (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hs.sqrt
  have h := hs'.add_const (c * w s)
  simp only [sub_add_cancel, zero_add] at h
  rwa [show (∑ t, ν₀ t) * (w s / ∑ t, w t) = c * w s by rw [hc]; ring]

/-- The hypothesis that a system can stay in its state is needed (`II:canonical-stay`): with two
states of the same energy and moves that always change the state, equations (5) and (6) hold and the
method is ergodic, but the ensemble oscillates. For the moves on a finite lattice of positions the
hypothesis holds, since the displacement zero has a positive probability (`latticeMove_ergodic`).
For displacements that are uniform in a square its probability is zero, and `convergence`, for the
continuous square, has an argument that does not use the hypothesis. -/
theorem canonical_limit_needs_stay :
    ∃ P : Fin 1 → Matrix Bool Bool ℝ, (∀ i, P i ∈ Matrix.rowStochastic ℝ Bool) ∧
      (∀ i, (P i).IsSymm) ∧
      (∀ r s, Relation.ReflTransGen (fun r s ↦ ∃ i, 0 < P i r s) r s) ∧
      ∃ ν₀ : Bool → ℝ, ∀ s,
        ¬ ∃ l, Tendsto (fun n ↦ ensemble (fun _ ↦ 0) 1 P ν₀ n s) atTop (𝓝 l) := by
  refine ⟨fun _ ↦ Matrix.of fun r s ↦ if r = s then 0 else 1, fun _ ↦ ?_, fun _ ↦ ?_, ?_,
    fun s ↦ if s then 1 else 0, ?_⟩
  · rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun r s ↦ ?_, fun r ↦ ?_⟩
    · change 0 ≤ if r = s then (0 : ℝ) else 1
      split_ifs <;> norm_num
    · cases r <;> simp
  · ext r s
    simp [eq_comm]
  · intro r s
    rcases eq_or_ne r s with rfl | hrs
    · exact .refl
    · exact .single ⟨0, by simp [hrs]⟩
  have key : ∀ n s, ensemble (fun _ : Bool ↦ (0 : ℝ)) 1
      (fun _ : Fin 1 ↦ Matrix.of fun r s ↦ if r = s then 0 else 1)
      (fun s ↦ if s then 1 else 0) n s = if (s = true ↔ Even n) then 1 else 0 := by
    intro n
    induction n with
    | zero => intro s; cases s <;> simp [ensemble]
    | succ n ih =>
      intro s
      simp only [ensemble, Matrix.vecMul, dotProduct, ih, Fintype.sum_bool]
      cases s <;> by_cases hn : Even n <;> simp [transition, allowed, Nat.even_add_one, hn]
  rintro s ⟨l, hl⟩
  have hdouble : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_id.const_mul_atTop' two_pos
  have h0 := hl.comp hdouble
  have h1 := hl.comp ((tendsto_add_atTop_nat 1).comp hdouble)
  have e0 : (fun n ↦ ensemble (fun _ : Bool ↦ (0 : ℝ)) 1
      (fun _ : Fin 1 ↦ Matrix.of fun r s ↦ if r = s then 0 else 1)
      (fun s ↦ if s then 1 else 0) n s) ∘ (fun n ↦ 2 * n) = fun _ ↦ if s = true then 1 else 0 := by
    funext n
    simp [key]
  have e1 : (fun n ↦ ensemble (fun _ : Bool ↦ (0 : ℝ)) 1
      (fun _ : Fin 1 ↦ Matrix.of fun r s ↦ if r = s then 0 else 1)
      (fun s ↦ if s then 1 else 0) n s) ∘ ((fun n ↦ n + 1) ∘ fun n ↦ 2 * n) =
      fun _ ↦ if s = true then 0 else 1 := by
    funext n
    cases s <;> simp [key]
  rw [e0] at h0
  rw [e1] at h1
  have h0' := tendsto_nhds_unique h0 tendsto_const_nhds
  have h1' := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [h0'] at h1'
  cases s <;> simp at h1'

/-- **A forbidden move counts the old configuration again** (`II:recount`), p. 8. If only the
configurations after allowed moves were counted, a state `s` of the canonical ensemble would be
counted with the frequency `exp (-E_s / kT)` times the chance that a move out of `s` is allowed. -/
theorem recount {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S) (hsymm : P.IsSymm) (s : S) :
    ∑ r, Real.exp (-E r / kT) * (P r s * allowed E kT r s) =
      Real.exp (-E s / kT) * (1 - ∑ t, P s t * (1 - allowed E kT s t)) := by
  have h : 1 - ∑ t, P s t * (1 - allowed E kT s t) = ∑ t, P s t * allowed E kT s t := by
    simp only [mul_sub, mul_one, sum_sub_distrib, Matrix.sum_row_of_mem_rowStochastic hP s]
    ring
  rw [h, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [mul_left_comm, exp_mul_allowed r s, hsymm.apply s r, mul_left_comm]

omit [Fintype S] [DecidableEq S] in
/-- **Removing the forbidden moves** (`II:recount`), p. 8. For two states with `E_r > E_s`, let
`ν_s` and `ν_r`, both positive, be the numbers of systems in them when the move is tried, and let
the a priori probability of a move from `s` to `r` be positive. Without the systems that tried to
move from `s` to `r` and were forbidden, the number in the state `s` is reduced relative to that in
`r`. -/
theorem recount_pair (hkT : 0 < kT) {P : Matrix S S ℝ} {r s : S} (hE : E s < E r)
    (hpos : 0 < P s r) {ν : S → ℝ} (hs : 0 < ν s) (hr : 0 < ν r) :
    (ν s - ν s * P s r * (1 - allowed E kT s r)) / ν r < ν s / ν r := by
  have h : allowed E kT s r < 1 := by
    rw [allowed_of_ge hE.le, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by linarith) hkT
  exact div_lt_div_of_pos_right
    (sub_lt_self _ (mul_pos (mul_pos hs hpos) (sub_pos.2 h))) hr

/-- The frequencies of `recount` are not canonical (`II:recount`): a state `s` from which a move can
increase the energy is counted too rarely compared with a state `r` of the highest energy, from
which every move is allowed. For two other states the comparison depends on the moves out of both.
-/
theorem recount_lt (hkT : 0 < kT) {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hsymm : P.IsSymm) {r s t : S} (hr : ∀ q, E q ≤ E r) (hst : E s < E t) (hpos : 0 < P s t) :
    (∑ q, Real.exp (-E q / kT) * (P q s * allowed E kT q s)) /
        ∑ q, Real.exp (-E q / kT) * (P q r * allowed E kT q r) <
      Real.exp (-E s / kT) / Real.exp (-E r / kT) := by
  have hr' : ∑ q, P r q * (1 - allowed E kT r q) = 0 :=
    sum_eq_zero fun q _ ↦ by rw [allowed_of_le (hr q), sub_self, mul_zero]
  have hs : 0 < ∑ q, P s q * (1 - allowed E kT s q) := by
    refine sum_pos' (fun q _ ↦ mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)
      (sub_nonneg.2 (allowed_le_one hkT.le s q))) ⟨t, mem_univ t, mul_pos hpos (sub_pos.2 ?_)⟩
    rw [allowed_of_ge hst.le, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by linarith) hkT
  rw [recount hP hsymm s, recount hP hsymm r, hr', sub_zero, mul_one]
  exact div_lt_div_of_pos_right
    (mul_lt_of_lt_one_right (Real.exp_pos _) (by linarith)) (Real.exp_pos _)

section Lattice

variable {D m : ℕ} [NeZero m]

/-- The a priori probabilities of a move of the particle `i` when the coordinates are multiples of a
smallest step, as in a machine with a finite number of digits: each coordinate of the particle
changes by one of the numbers `-a, …, a` of steps, all with the same probability. There are `m`
steps on a side of the periodic square. -/
noncomputable def latticeMove (a : ℕ) (i : Fin N) :
    Matrix (Fin N → Fin D → ZMod m) (Fin N → Fin D → ZMod m) ℝ :=
  Matrix.of fun r s ↦ (#{z : Fin D → Set.Icc (-a : ℤ) a |
    Function.update r i (fun k ↦ r i k + (z k : ℤ)) = s} : ℝ) / (2 * a + 1) ^ D

omit [NeZero N] in
private lemma latticeMove_mem_rowStochastic (a : ℕ) (i : Fin N) :
    latticeMove a i ∈ Matrix.rowStochastic ℝ (Fin N → Fin D → ZMod m) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  have hcard : Fintype.card (Set.Icc (-a : ℤ) a) = 2 * a + 1 := by
    have h := Int.card_fintype_Icc_of_le (a := -a) (b := a) (by omega)
    omega
  simp only [latticeMove, Matrix.of_apply]
  refine ⟨fun r s ↦ by positivity, fun r ↦ ?_⟩
  rw [← sum_div, div_eq_one_iff_eq (by positivity), ← Nat.cast_sum,
    ← card_eq_sum_card_fiberwise fun _ _ ↦ mem_coe.2 (mem_univ _), card_univ, Fintype.card_fun,
    hcard, Fintype.card_fin]
  push_cast
  rfl

omit [NeZero N] [NeZero m] in
/-- The displacements that carry the configuration `r` to `s` are the opposites of those that carry
`s` to `r`. -/
private lemma latticeMove_isSymm (a : ℕ) (i : Fin N) :
    (latticeMove a i : Matrix (Fin N → Fin D → ZMod m) _ ℝ).IsSymm := by
  have key : ∀ (r s : Fin N → Fin D → ZMod m) (z : Fin D → ℤ),
      Function.update r i (fun k ↦ r i k + (z k : ℤ)) = s →
        Function.update s i (fun k ↦ s i k + ((-z k : ℤ) : ZMod m)) = r := by
    rintro r s z rfl
    simp
  refine Matrix.IsSymm.ext fun r s ↦ ?_
  simp only [latticeMove, Matrix.of_apply]
  congr 2
  have hneg : ∀ x : Set.Icc (-a : ℤ) a, -(x : ℤ) ∈ Set.Icc (-a : ℤ) a := fun x ↦
    ⟨neg_le_neg x.property.2, by simpa using neg_le_neg x.property.1⟩
  refine card_bij' (fun z _ k ↦ ⟨-(z k : ℤ), hneg _⟩) (fun z _ k ↦ ⟨-(z k : ℤ), hneg _⟩)
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z _ ↦ by simp) (fun z _ ↦ by simp)
  · exact mem_filter.2 ⟨mem_univ _, key _ _ (fun k ↦ z k) (mem_filter.1 hz).2⟩
  · exact mem_filter.2 ⟨mem_univ _, key _ _ (fun k ↦ z k) (mem_filter.1 hz).2⟩

omit [NeZero N] [NeZero m] in
private lemma latticeMove_pos {a : ℕ} {i : Fin N} {r s : Fin N → Fin D → ZMod m}
    (z : Fin D → Set.Icc (-a : ℤ) a)
    (hz : Function.update r i (fun k ↦ r i k + (z k : ℤ)) = s) : 0 < latticeMove a i r s := by
  rw [latticeMove, Matrix.of_apply]
  exact div_pos (Nat.cast_pos.2 (card_pos.2 ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩⟩)) (by positivity)

omit [NeZero N] in
/-- Every configuration of the lattice is reached from every other one by displacements of one
coordinate of one particle by one step. -/
private lemma latticeMove_reach {a : ℕ} (ha : 0 < a) (r s : Fin N → Fin D → ZMod m) :
    Relation.ReflTransGen (fun r s ↦ ∃ i, 0 < latticeMove a i r s) r s := by
  -- the displacements that successive moves can produce
  let R : (Fin N → Fin D → ZMod m) → Prop := fun t ↦
    ∀ r, Relation.ReflTransGen (fun r s ↦ ∃ i, 0 < latticeMove a i r s) r (r + t)
  have hzero : R 0 := fun r ↦ by rw [add_zero]
  have hadd : ∀ t t', R t → R t' → R (t + t') := fun t t' h h' r ↦ by
    rw [← add_assoc]
    exact (h r).trans (h' _)
  have hstep : ∀ i k, R (Pi.single i (Pi.single k 1)) := fun i k r ↦ by
    refine .single ⟨i, latticeMove_pos (fun k' ↦ if k' = k then ⟨1, by constructor <;> omega⟩ else
      ⟨0, by constructor <;> omega⟩) ?_⟩
    funext j k'
    rcases eq_or_ne j i with rfl | hj
    · rcases eq_or_ne k' k with rfl | hk
      · simp
      · simp [hk]
    · simp [hj]
  have hnsmul : ∀ (n : ℕ) i k, R (Pi.single i (Pi.single k (n : ZMod m))) := fun n i k ↦ by
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      rw [Nat.cast_succ, Pi.single_add, Pi.single_add]
      exact hadd _ _ ih (hstep i k)
  have hall : ∀ t, R t := fun t ↦ by
    have ht : t = ∑ i, ∑ k, Pi.single i (Pi.single k ((t i k).val : ZMod m)) := by
      funext j l
      simp [Finset.sum_apply, Pi.single_apply, ite_apply]
    rw [ht]
    exact sum_induction _ R hadd hzero fun i _ ↦ sum_induction _ R hadd hzero fun k _ ↦ hnsmul _ i k
  simpa using hall (s - r) r

omit [NeZero N] in
/-- **The moves on a lattice of positions** (`II:reach-lattice`), p. 7: the a priori probabilities
are symmetric, a particle can stay in its place, and the method is ergodic, since a finite number of
moves leads from any state to any other one. -/
theorem latticeMove_ergodic {a : ℕ} (ha : 0 < a) :
    (∀ i, (latticeMove a i : Matrix (Fin N → Fin D → ZMod m) _ ℝ).IsSymm) ∧
      (∀ i (r : Fin N → Fin D → ZMod m), 0 < latticeMove a i r r) ∧
      ∀ r s : Fin N → Fin D → ZMod m,
        Relation.ReflTransGen (fun r s ↦ ∃ i, 0 < latticeMove a i r s) r s :=
  ⟨latticeMove_isSymm a,
    fun _ _ ↦ latticeMove_pos (fun _ ↦ ⟨0, by constructor <;> omega⟩) (by simp),
    latticeMove_reach ha⟩

/-- **The method on a lattice of positions** (`II:canonical-lattice`): for every energy the numbers
of the systems in the states tend to those of the canonical ensemble. -/
theorem lattice_canonical_limit (hkT : 0 < kT) {a : ℕ} (ha : 0 < a)
    (E : (Fin N → Fin D → ZMod m) → ℝ) (ν₀ : (Fin N → Fin D → ZMod m) → ℝ)
    (s : Fin N → Fin D → ZMod m) :
    Tendsto (fun n ↦ ensemble E kT (latticeMove a) ν₀ n s) atTop
      (𝓝 ((∑ t, ν₀ t) * (Real.exp (-E s / kT) / ∑ t, Real.exp (-E t / kT)))) := by
  obtain ⟨hsymm, hstay, hergodic⟩ := latticeMove_ergodic (N := N) (D := D) (m := m) ha
  exact canonical_limit hkT (latticeMove_mem_rowStochastic a) hsymm hstay hergodic ν₀ s

end Lattice

end Metropolis1953
