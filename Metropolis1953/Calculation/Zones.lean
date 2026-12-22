module

public import Metropolis1953.Defs

/-! # Section III B: the zones around a particle

The area between the circles with the radii `d₀` and `K d₀` is divided into 64 zones of equal area
(p. 11). The number of the pairs of particles in the zones, extrapolated to the distance `d₀`, gives the
density `n` in the equation of state (10). -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory Filter Topology

/-- The area `ΔA² = (K² - 1) π d₀² / 64` of a zone. -/
noncomputable def zoneArea (d₀ K : ℝ) : ℝ := (K ^ 2 - 1) * Real.pi * d₀ ^ 2 / 64

/-- Equation (12): the distance `r` is in the zone `m`. -/
def InZone (d₀ K : ℝ) (m : ℕ) (r : ℝ) : Prop :=
  (m - 1) * zoneArea d₀ K + Real.pi * d₀ ^ 2 < Real.pi * r ^ 2 ∧
    Real.pi * r ^ 2 ≤ m * zoneArea d₀ K + Real.pi * d₀ ^ 2

/-- **The sixty-four zones** (`eq:12`), p. 11: a distance `r` with `d₀ < r ≤ K d₀` is in exactly one of
the zones `1, …, 64`, and the others are in none of them. -/
theorem existsUnique_inZone {d₀ K : ℝ} (hd : 0 < d₀) (hK : 1 < K) {r : ℝ} (hr : 0 ≤ r) :
    (d₀ < r ∧ r ≤ K * d₀ ↔ ∃ m ∈ Icc 1 64, InZone d₀ K m r) ∧
      ∀ m m', InZone d₀ K m r → InZone d₀ K m' r → m = m' := by
  sorry

/-- **The zones have equal areas** (`eq:12`), p. 11. -/
theorem volume_inZone {d₀ K : ℝ} (hd : 0 < d₀) (hK : 1 < K) {m : ℕ} (hm : 1 ≤ m) :
    volume.real {y : Fin 2 → ℝ | InZone d₀ K m √(∑ k, y k ^ 2)} = zoneArea d₀ K := by
  sorry

open scoped Classical in
/-- The number `N_m` of the pairs of particles at a distance in the zone `m`. -/
noncomputable def zonePairs {N : ℕ} {L : ℝ} (d₀ K : ℝ) (m : ℕ) (x : Configuration 2 N L) : ℕ :=
  #{p : Fin N × Fin N | p.1 < p.2 ∧ InZone d₀ K m (minDist (x p.1) (x p.2))}

/-- **The zones give the density** (`IIIB:contact`), p. 11: for zones close to the surface, the canonical
average of `N_m` is `N / 2` times the density `n` near the surface times the area of a zone. -/
theorem tendsto_zonePairs {N : ℕ} {d₀ L n : ℝ} (hN : 0 < N) (hd : 0 < d₀) (hL : 0 < L)
    (h : Tendsto (densityNearContact N d₀ L) (𝓝[>] 0) (𝓝 n)) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun K ↦ (∫ x in allowedRegion N d₀ L,
        (zonePairs d₀ K m (fun i k ↦ (x i k : AddCircle L)) : ℝ)) / configurationIntegral N d₀ L /
          (N / 2 * zoneArea d₀ K)) (𝓝[>] 1) (𝓝 n) := by
  sorry

/-- **The factor between `N_{1/2}` and `n`** (`IIIB:contact`), pp. 11 and 17: if `N_{1/2}` is the mean
number of pairs in a zone, extrapolated to the distance `d₀`, then the equation of state (10) gives
`P A / N kT - 1 = π d₀² n / 2 = 64 N_{1/2} / (N (K² - 1))`. -/
theorem contact_formula {N : ℕ} {d₀ K n Nhalf : ℝ} (hN : 0 < N) (hd : 0 < d₀) (hK : 1 < K)
    (h : Nhalf = N / 2 * n * zoneArea d₀ K) :
    Real.pi * d₀ ^ 2 * n / 2 = 64 * Nhalf / (N * (K ^ 2 - 1)) := by
  sorry

/-- **The example of Fig. 5** (`IIIB:contact`), pp. 17 and 22: `ν = 5`, `K = 1.5`, `N = 224`, and
`N_{1/2} = 6301`, which gives `P A / N kT - 1 = 64 N_{1/2} / (N² (K² - 1)) = 6.43`. The factor `N²` in
place of `N` is that of the numbers of pairs added over the 224 configurations of a cycle. -/
theorem figure5 : |64 * 6301 / (224 ^ 2 * ((1.5 : ℝ) ^ 2 - 1)) - 6.43| < 0.005 := by
  sorry

/-- The value `N_{1/2} = 6301` of Fig. 5 is the mean of the three extrapolated values (`IV:average`),
p. 13. -/
theorem mean_of_runs : |((6367 : ℝ) + 6160 + 6377) / 3 - 6301| < 0.5 := by
  sorry

end Metropolis1953
