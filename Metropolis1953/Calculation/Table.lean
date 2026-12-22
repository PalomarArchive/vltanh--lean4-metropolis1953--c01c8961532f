module

public import Metropolis1953.Calculation.Parameters

/-! # Section IV: Table I

The columns of Table I (p. 16) that follow from formulas: the ratio `A / A₀` from equation (11), the
free volume theory `X₂`, the four term virial expansion `X₃` from equation (14), and
`P A₀ / N kT = (1 + X₁) A₀ / A` from the results `X₁` of the calculation. The numbers are compared
with the printed ones; half a unit of the last printed digit is the error of rounding. -/

@[expose] public section

namespace Metropolis1953

/-- The right side of equation (14) without the last term, for `x = A₀ / A`. -/
noncomputable def virialSum (x : ℝ) : ℝ :=
  1.813799 * x + 2.57269 * x ^ 2 + 3.179 * x ^ 3 + 3.38 * x ^ 4

/-- `P A / N kT - 1` in the free volume theory, as a function of `a = A / A₀`: the form for discs of
the equation of W. W. Wood, J. Chem. Phys. 20 (1952) 1334, whose note treats spheres in space and
has `(p v / kT) - 1 = 1 / (a / r₀ - 1)` for the distance `a` of nearest neighbours and the diameter
`r₀`. In the plane that ratio is `√(A / A₀)`. The paper cites the note and does not print the form
for discs. -/
noncomputable def freeVolume (a : ℝ) : ℝ :=
  1 / (√a - 1)

/-- Bounds of `A₀ / A`, the reciprocal of the ratio (11)b, from bounds of `2^(ν - 8)`. -/
private theorem inv_areaRatio_mem {ν ul uh lo hi : ℝ} (hl : ul ≤ 2 ^ (ν - 8))
    (hh : 2 ^ (ν - 8) ≤ uh) (h1 : uh ≤ 1) (hlo : lo ≤ 4 * 1.7320508075 / 7 * (1 - uh) ^ 2)
    (hhi : 4 * 1.7320508076 / 7 * (1 - ul) ^ 2 ≤ hi) :
    1 / areaRatio ν ∈ Set.Icc lo hi := by
  have h3 : (1.7320508075 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h3' : √3 ≤ (1.7320508076 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [equation11, one_div_one_div]
  constructor
  · refine hlo.trans ?_
    have : 0 ≤ 1 - uh := by linarith
    gcongr
  · refine le_trans ?_ hhi
    have : 0 ≤ 1 - (2 : ℝ) ^ (ν - 8) := by linarith
    gcongr

/-- A power of two with a rational exponent `a / n` lies between two numbers whose powers with the
exponent `n` enclose `2^a`. -/
private theorem two_rpow_mem {x ul uh : ℝ} (n : ℕ) (hn : n ≠ 0) (a : ℤ) (hx : x * n = a)
    (h0 : 0 ≤ uh) (hl : ul ^ n ≤ 2 ^ a) (hh : 2 ^ a ≤ uh ^ n) :
    ul ≤ 2 ^ x ∧ (2 : ℝ) ^ x ≤ uh := by
  have h : ((2 : ℝ) ^ x) ^ n = 2 ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, hx, Real.rpow_intCast]
  have h2 : (0 : ℝ) ≤ 2 ^ x := by positivity
  exact ⟨le_of_pow_le_pow_left₀ hn h2 (h ▸ hl), le_of_pow_le_pow_left₀ hn h0 (h ▸ hh)⟩

private theorem inv_areaRatio_2 :
    1 / areaRatio 2 ∈ Set.Icc (0.9590554759 : ℝ) 0.9590554770 := by
  obtain ⟨hl, hh⟩ := two_rpow_mem (x := 2 - 8) (ul := 1 / 64) (uh := 1 / 64)
    1 (by norm_num) (-6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact inv_areaRatio_mem hl hh (by norm_num) (by norm_num) (by norm_num)

private theorem inv_areaRatio_4 :
    1 / areaRatio 4 ∈ Set.Icc (0.8698915881 : ℝ) 0.8698915892 := by
  obtain ⟨hl, hh⟩ := two_rpow_mem (x := 4 - 8) (ul := 1 / 16) (uh := 1 / 16)
    1 (by norm_num) (-4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact inv_areaRatio_mem hl hh (by norm_num) (by norm_num) (by norm_num)

private theorem inv_areaRatio_5 :
    1 / areaRatio 5 ∈ Set.Icc (0.7577722278 : ℝ) 0.7577722289 := by
  obtain ⟨hl, hh⟩ := two_rpow_mem (x := 5 - 8) (ul := 1 / 8) (uh := 1 / 8)
    1 (by norm_num) (-3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact inv_areaRatio_mem hl hh (by norm_num) (by norm_num) (by norm_num)

private theorem inv_areaRatio_55 :
    1 / areaRatio 5.5 ∈ Set.Icc (0.6707456907 : ℝ) 0.6707456918 := by
  obtain ⟨hl, hh⟩ := two_rpow_mem (x := 5.5 - 8) (ul := 0.17677669529) (uh := 0.17677669530)
    2 (by norm_num) (-5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact inv_areaRatio_mem hl hh (by norm_num) (by norm_num) (by norm_num)

private theorem inv_areaRatio_6 :
    1 / areaRatio 6 ∈ Set.Icc (0.5567306162 : ℝ) 0.5567306173 := by
  obtain ⟨hl, hh⟩ := two_rpow_mem (x := 6 - 8) (ul := 1 / 4) (uh := 1 / 4)
    1 (by norm_num) (-2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact inv_areaRatio_mem hl hh (by norm_num) (by norm_num) (by norm_num)

private theorem inv_areaRatio_625 :
    1 / areaRatio 6.25 ∈ Set.Icc (0.4887201963 : ℝ) 0.4887201974 := by
  obtain ⟨hl, hh⟩ := two_rpow_mem (x := 6.25 - 8) (ul := 0.29730177875) (uh := 0.29730177876)
    4 (by norm_num) (-7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact inv_areaRatio_mem hl hh (by norm_num) (by norm_num) (by norm_num)

private theorem inv_areaRatio_65 :
    1 / areaRatio 6.5 ∈ Set.Icc (0.4136070207 : ℝ) 0.4136070218 := by
  obtain ⟨hl, hh⟩ := two_rpow_mem (x := 6.5 - 8) (ul := 0.35355339059) (uh := 0.35355339060)
    2 (by norm_num) (-3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact inv_areaRatio_mem hl hh (by norm_num) (by norm_num) (by norm_num)

private theorem inv_areaRatio_7 :
    1 / areaRatio 7 ∈ Set.Icc (0.2474358291 : ℝ) 0.2474358302 := by
  obtain ⟨hl, hh⟩ := two_rpow_mem (x := 7 - 8) (ul := 1 / 2) (uh := 1 / 2)
    1 (by norm_num) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact inv_areaRatio_mem hl hh (by norm_num) (by norm_num) (by norm_num)

private theorem areaRatio_close {ν lo hi t e : ℝ} (h : 1 / areaRatio ν ∈ Set.Icc lo hi)
    (h0 : 0 < lo) (hl : t - e < 1 / hi) (hh : 1 / lo < t + e) : |areaRatio ν - t| < e := by
  have h1 : areaRatio ν ≤ 1 / lo := by
    simpa using one_div_le_one_div_of_le h0 h.1
  have h2 : 1 / hi ≤ areaRatio ν := by
    simpa using one_div_le_one_div_of_le (h0.trans_le h.1) h.2
  rw [abs_lt]
  constructor <;> linarith

/-- The virial sum increases for `x ≥ 0`. -/
private theorem virialSum_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    virialSum x ≤ virialSum y := by
  unfold virialSum
  gcongr

private theorem virialSum_close {x lo hi t e : ℝ} (h : x ∈ Set.Icc lo hi)
    (h0 : 0 < lo) (hl : t - e < virialSum lo) (hh : virialSum hi < t + e) :
    |virialSum x - t| < e := by
  have h1 := virialSum_mono h0.le h.1
  have h2 := virialSum_mono (h0.le.trans h.1) h.2
  rw [abs_lt]
  constructor <;> linarith

private theorem freeVolume_close {ν lo hi t e : ℝ} (h : 1 / areaRatio ν ∈ Set.Icc lo hi)
    (h0 : 0 < lo) (he : 0 < e) (het : e < t) (hl : (1 + 1 / (t + e)) ^ 2 < 1 / hi)
    (hh : 1 / lo < (1 + 1 / (t - e)) ^ 2) : |freeVolume (areaRatio ν) - t| < e := by
  have h1 : areaRatio ν ≤ 1 / lo := by
    simpa using one_div_le_one_div_of_le h0 h.1
  have h2 : 1 / hi ≤ areaRatio ν := by
    simpa using one_div_le_one_div_of_le (h0.trans_le h.1) h.2
  have hte : 0 < t + e := by linarith
  have hte' : 0 < t - e := by linarith
  have h3 : 1 + 1 / (t + e) < √(areaRatio ν) := Real.lt_sqrt_of_sq_lt (hl.trans_le h2)
  have h4 : √(areaRatio ν) < 1 + 1 / (t - e) :=
    (Real.sqrt_lt' (by positivity)).2 (h1.trans_lt hh)
  have h5 : 0 < 1 / (t + e) := by positivity
  have h6 : 0 < √(areaRatio ν) - 1 := by linarith
  unfold freeVolume
  rw [abs_lt]
  constructor
  · have : t - e < 1 / (√(areaRatio ν) - 1) := by
      rw [lt_one_div hte' h6]
      linarith
    linarith
  · have : 1 / (√(areaRatio ν) - 1) < t + e := by
      rw [one_div_lt h6 hte]
      linarith
    linarith

private theorem pressure_close {ν a lo hi t e : ℝ} (h : 1 / areaRatio ν ∈ Set.Icc lo hi)
    (h0 : 0 < a) (hl : t - e < a * lo) (hh : a * hi < t + e) : |a / areaRatio ν - t| < e := by
  have h1 := mul_le_mul_of_nonneg_left h.1 h0.le
  have h2 := mul_le_mul_of_nonneg_left h.2 h0.le
  rw [div_eq_mul_one_div, abs_lt]
  constructor <;> linarith

/-- **Table I, the column `A / A₀`** (`IV:table`), p. 16. At `ν = 6.5` the value is `2.41775`, where
the paper prints `2.41751`. -/
theorem table_areaRatio :
    |areaRatio 2 - 1.04269| < 0.000005 ∧ |areaRatio 4 - 1.14957| < 0.000005 ∧
    |areaRatio 5 - 1.31966| < 0.000005 ∧ |areaRatio 5.5 - 1.4909| < 0.00005 ∧
    |areaRatio 6 - 1.7962| < 0.00005 ∧ |areaRatio 6.25 - 2.04616| < 0.000005 ∧
    |areaRatio 6.5 - 2.41775| < 0.000005 ∧ |areaRatio 7 - 4.04145| < 0.000005 := by
  exact ⟨areaRatio_close inv_areaRatio_2 (by norm_num) (by norm_num) (by norm_num),
    areaRatio_close inv_areaRatio_4 (by norm_num) (by norm_num) (by norm_num),
    areaRatio_close inv_areaRatio_5 (by norm_num) (by norm_num) (by norm_num),
    areaRatio_close inv_areaRatio_55 (by norm_num) (by norm_num) (by norm_num),
    areaRatio_close inv_areaRatio_6 (by norm_num) (by norm_num) (by norm_num),
    areaRatio_close inv_areaRatio_625 (by norm_num) (by norm_num) (by norm_num),
    areaRatio_close inv_areaRatio_65 (by norm_num) (by norm_num) (by norm_num),
    areaRatio_close inv_areaRatio_7 (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Table I, the column `X₂`** (`IV:table`), p. 16: the free volume theory. The formula gives
`47.341` at `ν = 2` and `4.5246` at `ν = 5.5`, where the paper prints `47.35` and `4.53`. -/
theorem table_freeVolume :
    |freeVolume (areaRatio 2) - 47.35| < 0.009 ∧ |freeVolume (areaRatio 4) - 13.85| < 0.005 ∧
    |freeVolume (areaRatio 5) - 6.72| < 0.005 ∧ |freeVolume (areaRatio 5.5) - 4.53| < 0.006 ∧
    |freeVolume (areaRatio 6) - 2.939| < 0.0005 ∧ |freeVolume (areaRatio 6.25) - 2.323| < 0.0005 ∧
    |freeVolume (areaRatio 6.5) - 1.802| < 0.0005 ∧
    |freeVolume (areaRatio 7) - 0.990| < 0.0005 := by
  refine ⟨freeVolume_close inv_areaRatio_2 ?_ ?_ ?_ ?_ ?_,
    freeVolume_close inv_areaRatio_4 ?_ ?_ ?_ ?_ ?_,
    freeVolume_close inv_areaRatio_5 ?_ ?_ ?_ ?_ ?_,
    freeVolume_close inv_areaRatio_55 ?_ ?_ ?_ ?_ ?_,
    freeVolume_close inv_areaRatio_6 ?_ ?_ ?_ ?_ ?_,
    freeVolume_close inv_areaRatio_625 ?_ ?_ ?_ ?_ ?_,
    freeVolume_close inv_areaRatio_65 ?_ ?_ ?_ ?_ ?_,
    freeVolume_close inv_areaRatio_7 ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

/-- **Table I, the column `X₃`** (`IV:table`), p. 16: the four term virial expansion. -/
theorem table_virial :
    |virialSum (1 / areaRatio 2) - 9.77| < 0.005 ∧ |virialSum (1 / areaRatio 4) - 7.55| < 0.005 ∧
    |virialSum (1 / areaRatio 5) - 5.35| < 0.005 ∧ |virialSum (1 / areaRatio 5.5) - 4.02| < 0.005 ∧
    |virialSum (1 / areaRatio 6) - 2.680| < 0.0005 ∧
    |virialSum (1 / areaRatio 6.25) - 2.065| < 0.0005 ∧
    |virialSum (1 / areaRatio 6.5) - 1.514| < 0.0005 ∧
    |virialSum (1 / areaRatio 7) - 0.667| < 0.0005 := by
  exact ⟨virialSum_close inv_areaRatio_2 (by norm_num)
      (by norm_num [virialSum]) (by norm_num [virialSum]),
    virialSum_close inv_areaRatio_4 (by norm_num)
      (by norm_num [virialSum]) (by norm_num [virialSum]),
    virialSum_close inv_areaRatio_5 (by norm_num)
      (by norm_num [virialSum]) (by norm_num [virialSum]),
    virialSum_close inv_areaRatio_55 (by norm_num)
      (by norm_num [virialSum]) (by norm_num [virialSum]),
    virialSum_close inv_areaRatio_6 (by norm_num)
      (by norm_num [virialSum]) (by norm_num [virialSum]),
    virialSum_close inv_areaRatio_625 (by norm_num)
      (by norm_num [virialSum]) (by norm_num [virialSum]),
    virialSum_close inv_areaRatio_65 (by norm_num)
      (by norm_num [virialSum]) (by norm_num [virialSum]),
    virialSum_close inv_areaRatio_7 (by norm_num)
      (by norm_num [virialSum]) (by norm_num [virialSum])⟩

/-- **Table I, the column `P A₀ / N kT`** (`IV:table`), p. 16, from the printed values of
`X₁ = P A / N kT - 1`. The first two entries differ from the quotient by slightly more than half a
unit of the last digit, as they can when `X₁` is rounded. -/
theorem table_pressure :
    |(1 + 49.17) / areaRatio 2 - 48.11| < 0.006 ∧ |(1 + 13.95) / areaRatio 4 - 13.01| < 0.006 ∧
    |(1 + 6.43) / areaRatio 5 - 5.63| < 0.005 ∧ |(1 + 4.41) / areaRatio 5.5 - 3.63| < 0.005 ∧
    |(1 + 2.929) / areaRatio 6 - 2.187| < 0.0005 ∧ |(1 + 2.186) / areaRatio 6.25 - 1.557| < 0.0005 ∧
    |(1 + 1.486) / areaRatio 6.5 - 1.028| < 0.0005 ∧
    |(1 + 0.6766) / areaRatio 7 - 0.4149| < 0.00005 := by
  exact ⟨pressure_close inv_areaRatio_2 (by norm_num) (by norm_num) (by norm_num),
    pressure_close inv_areaRatio_4 (by norm_num) (by norm_num) (by norm_num),
    pressure_close inv_areaRatio_5 (by norm_num) (by norm_num) (by norm_num),
    pressure_close inv_areaRatio_55 (by norm_num) (by norm_num) (by norm_num),
    pressure_close inv_areaRatio_6 (by norm_num) (by norm_num) (by norm_num),
    pressure_close inv_areaRatio_625 (by norm_num) (by norm_num) (by norm_num),
    pressure_close inv_areaRatio_65 (by norm_num) (by norm_num) (by norm_num),
    pressure_close inv_areaRatio_7 (by norm_num) (by norm_num) (by norm_num)⟩

/-- **The error of the last virial coefficient** (`V:error`), p. 15: for `A / A₀ > 2.5` an error of
5 per cent in the last term of (14) is less than 3 per cent of the sum, the average error of the
calculation (p. 13). The paper says the same of the succeeding terms of the expansion, which is not
proved here. -/
theorem last_coefficient_error {a : ℝ} (ha : 2.5 < a) :
    0.05 * (3.38 * (1 / a) ^ 4) < 0.03 * virialSum (1 / a) := by
  have h0 : 0 < 1 / a := by positivity
  have h1 : 1 / a < 0.4 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have h3 : (1 / a) ^ 3 < 0.4 ^ 3 := by gcongr
  have h4 : (1 / a) ^ 4 = 1 / a * (1 / a) ^ 3 := by ring
  have h5 : 1 / a * (1 / a) ^ 3 ≤ 1 / a * 0.4 ^ 3 := by gcongr
  unfold virialSum
  rw [h4]
  nlinarith [pow_pos h0 2, pow_pos h0 3, mul_pos h0 (pow_pos h0 3)]

end Metropolis1953
