module

public import Metropolis1953.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! # Section III B: the lattice and the parameters of the calculation

The calculation has 224 particles in the unit square, at first in a trigonal lattice. The diameter
`d₀` is given by the auxiliary parameter `ν`, equation (11), and compared with the close packing. -/

@[expose] public section

namespace Metropolis1953

open Finset

/-- The positions at first (Fig. 2): sixteen rows of fourteen particles, alternate rows displaced
relative to each other by half the distance `1 / 14`. -/
noncomputable def trigonalLattice (p : Fin 16 × Fin 14) : Fin 2 → AddCircle (1 : ℝ) :=
  ![((p.2 / 14 + (p.1 % 2 : ℕ) / 28 : ℝ) : AddCircle (1 : ℝ)), ((p.1 / 16 : ℝ) : AddCircle (1 : ℝ))]

/-- The distance from `n` to the nearest multiple of `224`. -/
private def circDist (n : ℕ) : ℕ := min (n % 224) (224 - n % 224)

/-- The square of the distance of two particles of the lattice in the unit `1 / 224`, where the
second is `d.1` rows and `d.2` places further than the first, and `s` is the parity of the row of
the first. -/
private def sqDist (s : Fin 2) (d : Fin 16 × Fin 14) : ℕ :=
  circDist (16 * d.2 + 8 * ((s + d.1) % 2) + 224 - 8 * s) ^ 2 + circDist (14 * d.1) ^ 2

private theorem circDist_row :
    ∀ i i' : Fin 16, circDist (14 * i + 224 - 14 * i') = circDist (14 * (i' - i : Fin 16)) := by
  decide +kernel

private theorem parity_row :
    ∀ i i' : Fin 16, (i % 2 + (i' - i : Fin 16)) % 2 = (i' % 2 : ℕ) := by
  decide +kernel

private theorem circDist_place : ∀ (s s' : Fin 2) (j j' : Fin 14),
    circDist (16 * j + 8 * s + 224 - (16 * j' + 8 * s')) =
      circDist (16 * (j' - j : Fin 14) + 8 * s' + 224 - 8 * s) := by
  decide +kernel

private theorem sqDist_cases : ∀ (s : Fin 2) (d : Fin 16 × Fin 14), d ≠ 0 →
    (sqDist s d = 256 ∨ sqDist s d = 260) ∨ 772 ≤ sqDist s d := by
  decide +kernel

private theorem card_sqDist : ∀ s : Fin 2,
    #{d | d ≠ 0 ∧ (sqDist s d = 256 ∨ sqDist s d = 260)} = 6 := by
  decide +kernel

/-- The distance of a coordinate difference to the nearest integer, in the unit `1 / 224`. -/
private theorem norm_coe_sub {a b : ℕ} (hb : b ≤ 224) {x y : ℝ} (hx : x = a / 224)
    (hy : y = b / 224) :
    ‖(x : AddCircle (1 : ℝ)) - (y : AddCircle (1 : ℝ))‖ = circDist (a + 224 - b) / 224 := by
  have h := AddCircle.norm_div_natCast (p := (1 : ℝ)) (m := a + 224 - b) (n := 224)
  rw [mul_one, one_mul] at h
  have h' : ((a + 224 - b : ℕ) : ℝ) / (224 : ℕ) = x - y + 1 := by
    rw [Nat.cast_sub (by lia), hx, hy]
    push_cast
    ring
  rw [h', AddCircle.coe_add, AddCircle.coe_period, add_zero, AddCircle.coe_sub] at h
  rw [h, circDist]
  norm_cast

/-- The row parity of a particle. -/
private def rowParity (p : Fin 16 × Fin 14) : Fin 2 := ⟨p.1 % 2, Nat.mod_lt _ two_pos⟩

private theorem minDist_eq (p q : Fin 16 × Fin 14) :
    minDist (trigonalLattice p) (trigonalLattice q) = √(sqDist (rowParity p) (q - p)) / 224 := by
  have h0 : ‖trigonalLattice p 0 - trigonalLattice q 0‖ = _ :=
    norm_coe_sub (a := 16 * p.2 + 8 * (p.1 % 2)) (b := 16 * q.2 + 8 * (q.1 % 2)) (by lia)
      (by push_cast; ring) (by push_cast; ring)
  have h1 : ‖trigonalLattice p 1 - trigonalLattice q 1‖ = _ :=
    norm_coe_sub (a := 14 * p.1) (b := 14 * q.1) (by lia)
      (by push_cast; ring) (by push_cast; ring)
  have h2 := circDist_place (rowParity p) (rowParity q) p.2 q.2
  simp only [rowParity] at h2
  rw [h2] at h0
  rw [circDist_row] at h1
  rw [minDist, Fin.sum_univ_two, h0, h1, sqDist, rowParity, Prod.fst_sub, Prod.snd_sub,
    parity_row, div_pow, div_pow, ← add_div, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq (by norm_num)]
  push_cast
  rfl

private theorem near_iff {n : ℕ} (h : (n = 256 ∨ n = 260) ∨ 772 ≤ n) :
    (|√n / 224 - 1 / 14| < 1 / 1000 ↔ n = 256 ∨ n = 260) ∧
      (n = 256 ∨ n = 260 ∨ (12 / 100 : ℝ) < √n / 224) := by
  rcases h with h | h
  · refine ⟨iff_of_true ?_ h, h.elim .inl fun h ↦ .inr (.inl h)⟩
    have h1 : (16 : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by rcases h with rfl | rfl <;> norm_num)
    have h2 : √n ≤ (16.2 : ℝ) :=
      Real.sqrt_le_iff.2 ⟨by norm_num, by rcases h with rfl | rfl <;> norm_num⟩
    rw [abs_lt]
    constructor <;> linarith
  · have h1 : (27 : ℝ) ≤ √n := Real.le_sqrt_of_sq_le (by
      have : (772 : ℝ) ≤ n := by exact_mod_cast h
      linarith)
    refine ⟨iff_of_false (fun h2 ↦ ?_) (by lia), .inr (.inr (by linarith))⟩
    linarith [(abs_lt.1 h2).2]

/-- **Six nearest neighbours** (`IIIB:lattice`), p. 10: each particle of the lattice has six
neighbours at distances that differ from `d = 1 / 14` by less than `0.001`, and the distance of all
other particles is more than `0.12`. -/
theorem trigonalLattice_neighbours (p : Fin 16 × Fin 14) :
    #{q | q ≠ p ∧ |minDist (trigonalLattice p) (trigonalLattice q) - 1 / 14| < 1 / 1000} = 6 ∧
      ∀ q ≠ p, |minDist (trigonalLattice p) (trigonalLattice q) - 1 / 14| < 1 / 1000 ∨
        12 / 100 < minDist (trigonalLattice p) (trigonalLattice q) := by
  have hc : ∀ q ≠ p, _ := fun q hq ↦
    near_iff (sqDist_cases (rowParity p) (q - p) (sub_ne_zero.2 hq))
  simp only [minDist_eq]
  refine ⟨?_, fun q hq ↦ ?_⟩
  · rw [← card_sqDist (rowParity p)]
    refine card_equiv (Equiv.subRight p) fun q ↦ ?_
    simp only [mem_filter_univ, Equiv.subRight_apply, ne_eq, sub_eq_zero]
    exact and_congr_right fun hq ↦ (hc q hq).1
  · obtain ⟨h1, h2⟩ := hc q hq
    rw [h1, or_assoc]
    exact h2

/-- The spheres of the lattice do not overlap when their diameter is at most `1 / 14`
(`IIIB:lattice`). -/
theorem trigonalLattice_noOverlap {d₀ : ℝ} (hd : d₀ ≤ 1 / 14) {p q : Fin 16 × Fin 14} (h : p ≠ q) :
    d₀ ≤ minDist (trigonalLattice p) (trigonalLattice q) := by
  have h1 : 256 ≤ sqDist (rowParity p) (q - p) := by
    have := sqDist_cases (rowParity p) (q - p) (sub_ne_zero.2 h.symm)
    lia
  have h2 : (16 : ℝ) ≤ √(sqDist (rowParity p) (q - p)) := Real.le_sqrt_of_sq_le (by
    have : (256 : ℝ) ≤ sqDist (rowParity p) (q - p) := by exact_mod_cast h1
    linarith)
  rw [minDist_eq]
  linarith

/-- **The unit cell of the close packing** (`IIIB:cell`), p. 11: a parallelogram with the interior
angle `60°`, the side `d₀` and the altitude `√3 / 2 d₀`, so with the area `√3 / 2 d₀²`. -/
theorem unitCell {d₀ : ℝ} (hd : 0 < d₀) :
    let a : EuclideanSpace ℝ (Fin 2) := !₂[d₀, 0]
    let b : EuclideanSpace ℝ (Fin 2) := !₂[d₀ / 2, √3 / 2 * d₀]
    ‖a‖ = d₀ ∧ ‖b‖ = d₀ ∧ InnerProductGeometry.angle a b = Real.pi / 3 ∧
      |!![a 0, a 1; b 0, b 1].det| = √3 / 2 * d₀ ^ 2 := by
  intro a b
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha : ‖a‖ = d₀ := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq
      (sum_nonneg fun _ _ ↦ sq_nonneg _) hd.le]
    simp [a, Fin.sum_univ_two, sq]
  have hb : ‖b‖ = d₀ := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq
      (sum_nonneg fun _ _ ↦ sq_nonneg _) hd.le]
    simp only [b, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination d₀ ^ 2 / 4 * h3
  refine ⟨ha, hb, ?_, ?_⟩
  · have hi : inner ℝ a b = d₀ * d₀ * (1 / 2) := by
      simp only [a, b, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [InnerProductGeometry.angle, ha, hb, hi, mul_div_cancel_left₀ _ (by positivity),
      ← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  · have h : !![a 0, a 1; b 0, b 1].det = √3 / 2 * d₀ ^ 2 := by
      simp only [Matrix.det_fin_two_of, a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [h, abs_of_nonneg (by positivity)]

/-- The spheres of diameter `d₀` at the corners of the unit cells touch, and do not overlap: the
distance of two different corners is at least `d₀` (`IIIB:cell`). -/
theorem unitCell_noOverlap {d₀ : ℝ} (hd : 0 < d₀) {j k : ℤ} (h : (j, k) ≠ 0) :
    d₀ ≤ ‖(j : ℝ) • (!₂[d₀, 0] : EuclideanSpace ℝ (Fin 2)) +
      (k : ℝ) • !₂[d₀ / 2, √3 / 2 * d₀]‖ := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- the quadratic form of the lattice is at least one
  have hjk : 1 ≤ j ^ 2 + j * k + k ^ 2 := by
    by_contra! hlt
    have hk : k = 0 := by
      rw [← sq_eq_zero_iff]
      nlinarith [sq_nonneg (2 * j + k), sq_nonneg k]
    have hj : j = 0 := by
      rw [← sq_eq_zero_iff]
      subst hk
      nlinarith [sq_nonneg j]
    exact h (by rw [hj, hk]; rfl)
  have hjk' : (1 : ℝ) ≤ j ^ 2 + j * k + k ^ 2 := by exact_mod_cast hjk
  rw [EuclideanSpace.norm_eq]
  refine Real.le_sqrt_of_sq_le ?_
  have hsum : ∑ i, ‖((j : ℝ) • (!₂[d₀, 0] : EuclideanSpace ℝ (Fin 2)) +
      (k : ℝ) • !₂[d₀ / 2, √3 / 2 * d₀]) i‖ ^ 2 = d₀ ^ 2 * (j ^ 2 + j * k + k ^ 2) := by
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    linear_combination d₀ ^ 2 * k ^ 2 / 4 * h3
  rw [hsum]
  exact le_mul_of_one_le_right (by positivity) hjk'

/-- The forbidden distance `d₀ = d (1 - 2^(ν - 8))` with `d = 1 / 14`, equation (11)a. -/
noncomputable def diameter (ν : ℝ) : ℝ := 1 / 14 * (1 - 2 ^ (ν - 8))

/-- The ratio `A / A₀` of the unit area to the area `A₀ = 224 (√3 / 2) d₀²` of the particles in the
close packing. -/
noncomputable def areaRatio (ν : ℝ) : ℝ := 1 / (224 * (√3 / 2 * diameter ν ^ 2))

/-- **Equation (11)b** (`eq:11`), p. 11: `A / A₀ = 1 / (c (1 - 2^(ν - 8))²)` with `c = 4 √3 / 7`. -/
theorem equation11 (ν : ℝ) : areaRatio ν = 1 / (4 * √3 / 7 * (1 - 2 ^ (ν - 8)) ^ 2) := by
  rw [areaRatio, diameter]
  congr 1
  ring

/-- The constant of equation (11)b, `0.98974332` in eight decimals (`eq:11`). The paper prints
`0.98974329`. -/
theorem equation11_constant : |4 * √3 / 7 - 0.98974332| < 0.5e-8 := by
  have h1 : (1.7320508075 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √3 < (1.7320508076 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [abs_lt]
  constructor <;> linarith

end Metropolis1953
