module

public import Metropolis1953.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! # Section III B: the lattice and the parameters of the calculation

The calculation has 224 particles in the unit square, at first in a trigonal lattice. The diameter `d₀` is
given by the auxiliary parameter `ν`, equation (11), and compared with the close packing. -/

@[expose] public section

namespace Metropolis1953

open Finset

/-- The positions at first (Fig. 2): sixteen rows of fourteen particles, alternate rows displaced
relative to each other by half the distance `1 / 14`. -/
noncomputable def trigonalLattice (p : Fin 16 × Fin 14) : Fin 2 → AddCircle (1 : ℝ) :=
  ![((p.2 / 14 + (p.1 % 2 : ℕ) / 28 : ℝ) : AddCircle (1 : ℝ)), ((p.1 / 16 : ℝ) : AddCircle (1 : ℝ))]

/-- **Six nearest neighbours** (`IIIB:lattice`), p. 10: each particle of the lattice has six neighbours at
distances that differ from `d = 1 / 14` by less than `0.001`, and the distance of all other particles
is more than `0.12`. -/
theorem trigonalLattice_neighbours (p : Fin 16 × Fin 14) :
    #{q | q ≠ p ∧ |minDist (trigonalLattice p) (trigonalLattice q) - 1 / 14| < 1 / 1000} = 6 ∧
      ∀ q ≠ p, |minDist (trigonalLattice p) (trigonalLattice q) - 1 / 14| < 1 / 1000 ∨
        12 / 100 < minDist (trigonalLattice p) (trigonalLattice q) := by
  sorry

/-- The spheres of the lattice do not overlap when their diameter is at most `1 / 14` (`IIIB:lattice`). -/
theorem trigonalLattice_noOverlap {d₀ : ℝ} (hd : d₀ ≤ 1 / 14) {p q : Fin 16 × Fin 14} (h : p ≠ q) :
    d₀ ≤ minDist (trigonalLattice p) (trigonalLattice q) := by
  sorry

/-- **The unit cell of the close packing** (`IIIB:cell`), p. 11: a parallelogram with the interior angle
`60°`, the side `d₀` and the altitude `√3 / 2 d₀`, so with the area `√3 / 2 d₀²`. -/
theorem unitCell {d₀ : ℝ} (hd : 0 < d₀) :
    let a : EuclideanSpace ℝ (Fin 2) := !₂[d₀, 0]
    let b : EuclideanSpace ℝ (Fin 2) := !₂[d₀ / 2, √3 / 2 * d₀]
    ‖a‖ = d₀ ∧ ‖b‖ = d₀ ∧ InnerProductGeometry.angle a b = Real.pi / 3 ∧
      |!![a 0, a 1; b 0, b 1].det| = √3 / 2 * d₀ ^ 2 := by
  sorry

/-- The spheres of diameter `d₀` at the corners of the unit cells touch, and do not overlap: the distance
of two different corners is at least `d₀` (`IIIB:cell`). -/
theorem unitCell_noOverlap {d₀ : ℝ} (hd : 0 < d₀) {j k : ℤ} (h : (j, k) ≠ 0) :
    d₀ ≤ ‖(j : ℝ) • (!₂[d₀, 0] : EuclideanSpace ℝ (Fin 2)) + (k : ℝ) • !₂[d₀ / 2, √3 / 2 * d₀]‖ := by
  sorry

/-- The forbidden distance `d₀ = d (1 - 2^(ν - 8))` with `d = 1 / 14`, equation (11)a. -/
noncomputable def diameter (ν : ℝ) : ℝ := 1 / 14 * (1 - 2 ^ (ν - 8))

/-- The ratio `A / A₀` of the unit area to the area `A₀ = 224 (√3 / 2) d₀²` of the particles in the close
packing. -/
noncomputable def areaRatio (ν : ℝ) : ℝ := 1 / (224 * (√3 / 2 * diameter ν ^ 2))

/-- **Equation (11)b** (`eq:11`), p. 11: `A / A₀ = 1 / (c (1 - 2^(ν - 8))²)` with `c = 4 √3 / 7`. -/
theorem equation11 (ν : ℝ) : areaRatio ν = 1 / (4 * √3 / 7 * (1 - 2 ^ (ν - 8)) ^ 2) := by
  sorry

/-- The constant of equation (11)b, `0.98974332` in eight decimals (`eq:11`). The paper prints
`0.98974329`. -/
theorem equation11_constant : |4 * √3 / 7 - 0.98974332| < 0.5e-8 := by
  sorry

end Metropolis1953
