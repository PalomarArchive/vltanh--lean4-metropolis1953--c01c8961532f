module

public import Metropolis1953.Defs
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Section II: the energy and the canonical average

The minimum distance and its images (p. 3), the energy (1) and its symmetry, and the canonical average
(2), from which the momenta separate off (p. 4). -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory

section Images

variable {D : ℕ} {L : ℝ}

/-- The distance between the point `a` and the image of the point `b` in the square with the index `n`,
an integer for each coordinate. -/
noncomputable def imageDist (L : ℝ) (a b : Fin D → ℝ) (n : Fin D → ℤ) : ℝ :=
  √(∑ k, (a k - (b k + n k * L)) ^ 2)

/-- **The minimum distance** (`II:minimum-distance`), p. 3: the shortest distance between a particle `A`
and any of the particles `B`, of which there is one in each of the squares. It is attained. -/
theorem isLeast_minDist (hL : 0 < L) (a b : Fin D → ℝ) :
    IsLeast (Set.range (imageDist L a b))
      (minDist (fun k ↦ (a k : AddCircle L)) (fun k ↦ (b k : AddCircle L))) := by
  sorry

/-- **Only one image counts** (`II:one-image`), pp. 3 and 4: at most one of the images of `B` is at a
distance less than `L / 2` from `A`. -/
theorem image_unique (hL : 0 < L) (a b : Fin D → ℝ) {n n' : Fin D → ℤ}
    (hn : imageDist L a b n < L / 2) (hn' : imageDist L a b n' < L / 2) : n = n' := by
  sorry

/-- For a potential that vanishes from the distance `L / 2` on, the sum over all images of `B` is the
potential at the minimum distance (`II:one-image`). -/
theorem tsum_image_eq (hL : 0 < L) {V : ℝ → ℝ} (hV : ∀ r, L / 2 ≤ r → V r = 0) (a b : Fin D → ℝ) :
    ∑' n, V (imageDist L a b n) =
      V (minDist (fun k ↦ (a k : AddCircle L)) (fun k ↦ (b k : AddCircle L))) := by
  sorry

end Images

section Canonical

variable {D N : ℕ} {L : ℝ}

/-- **Interchange of particles** (`II:interchange`), footnote of p. 7: the energy does not change when
the particles are interchanged. -/
theorem energy_comp_perm (V : ℝ → ℝ) (x : Configuration D N L) (σ : Equiv.Perm (Fin N)) :
    energy V (x ∘ σ) = energy V x := by
  sorry

/-- The canonical average does not change when the particles are interchanged (`II:interchange`). -/
theorem canonicalAverage_comp_perm [Fact (0 < L)] (V : ℝ → ℝ) (kT : ℝ) (F : Configuration D N L → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    canonicalAverage V kT (fun x ↦ F (x ∘ σ)) = canonicalAverage V kT F := by
  sorry

/-- The total energy of `N` particles of mass `m` with the momenta `p` and the positions `q`. -/
noncomputable def totalEnergy (V : ℝ → ℝ) (m : ℝ) (p : Fin N → Fin D → ℝ) (q : Configuration D N L) : ℝ :=
  (∑ i, ∑ k, p i k ^ 2) / (2 * m) + energy V q

/-- **Equation (2)** (`eq:2`), p. 4: the canonical average over the phase space of a function of the
positions is the average over the configurations, since the integrals over the momenta separate off. -/
theorem canonicalAverage_eq_phaseSpace [Fact (0 < L)] (V : ℝ → ℝ) {kT m : ℝ} (hkT : 0 < kT) (hm : 0 < m)
    (F : Configuration D N L → ℝ) :
    (∫ z : (Fin N → Fin D → ℝ) × Configuration D N L,
        F z.2 * Real.exp (-totalEnergy V m z.1 z.2 / kT)) /
      (∫ z : (Fin N → Fin D → ℝ) × Configuration D N L, Real.exp (-totalEnergy V m z.1 z.2 / kT)) =
      canonicalAverage V kT F := by
  sorry

end Canonical

end Metropolis1953
