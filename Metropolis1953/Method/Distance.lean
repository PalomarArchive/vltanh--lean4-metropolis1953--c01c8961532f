module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Metropolis1953.Defs

/-! # The distance and the energy in the periodic square

The minimum distance between two particles is a distance, continuous and measurable, and the energy
is a measurable function of the configuration. -/

@[expose] public section

namespace Metropolis1953

variable {D N : ℕ} {L : ℝ}

/-- The minimum distance is the Euclidean distance of the pairs of points on the circle. -/
theorem minDist_eq_dist (a b : Fin D → AddCircle L) :
    minDist a b = dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) := by
  rw [PiLp.dist_eq_of_L2]
  simp only [minDist, dist_eq_norm]

/-- The minimum distance is symmetric. -/
theorem minDist_comm (a b : Fin D → AddCircle L) : minDist a b = minDist b a := by
  simp only [minDist, norm_sub_rev]

/-- The minimum distance is nonnegative. -/
theorem minDist_nonneg (a b : Fin D → AddCircle L) : 0 ≤ minDist a b := Real.sqrt_nonneg _

/-- The minimum distance satisfies the triangle inequality. -/
theorem minDist_triangle (a b c : Fin D → AddCircle L) :
    minDist a c ≤ minDist a b + minDist b c := by
  simp only [minDist_eq_dist]
  exact dist_triangle _ _ _

/-- The minimum distance depends on the difference of the positions only. -/
theorem minDist_sub_zero (a b : Fin D → AddCircle L) : minDist (a - b) 0 = minDist a b := by
  simp [minDist]

/-- The minimum distance depends continuously on the positions. -/
@[fun_prop]
theorem continuous_minDist {X : Type*} [TopologicalSpace X] {f g : X → Fin D → AddCircle L}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ minDist (f x) (g x) := by
  unfold minDist
  fun_prop

/-- The minimum distance is a measurable function of the positions. -/
@[fun_prop]
theorem measurable_minDist {Ω : Type*} [MeasurableSpace Ω] {a b : Ω → Fin D → AddCircle L}
    (ha : Measurable a) (hb : Measurable b) : Measurable fun ω ↦ minDist (a ω) (b ω) := by
  unfold minDist
  fun_prop

/-- The energy is a measurable function of the configuration. -/
theorem measurable_energy {V : ℝ → ℝ} (hV : Measurable V) :
    Measurable (energy V : Configuration D N L → ℝ) := by
  unfold energy
  fun_prop

end Metropolis1953
