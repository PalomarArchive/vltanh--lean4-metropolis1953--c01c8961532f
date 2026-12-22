module

public import Metropolis1953.Method.Energy

/-! # Section III A: the velocities

For any potential that does not depend on the velocities the velocity distribution is Maxwellian, hence
isotropic (pp. 9 and 10), and the mean kinetic energy of `N` particles in the plane is `N k T`. -/

@[expose] public section

namespace Metropolis1953

open Finset MeasureTheory

variable {D N : ℕ} {L : ℝ} [Fact (0 < L)]

/-- The canonical average over the phase space. -/
noncomputable def phaseAverage (V : ℝ → ℝ) (kT m : ℝ)
    (G : (Fin N → Fin D → ℝ) → Configuration D N L → ℝ) : ℝ :=
  (∫ z : (Fin N → Fin D → ℝ) × Configuration D N L,
      G z.1 z.2 * Real.exp (-totalEnergy V m z.1 z.2 / kT)) /
    ∫ z : (Fin N → Fin D → ℝ) × Configuration D N L, Real.exp (-totalEnergy V m z.1 z.2 / kT)

/-- **The Maxwellian distribution** (`IIIA:maxwell`), pp. 9 and 10: whatever the potential, the momentum
of a particle has the density proportional to `exp (-|p|² / 2 m k T)`. -/
theorem phaseAverage_momentum {V : ℝ → ℝ} {kT m : ℝ} (hkT : 0 < kT) (hm : 0 < m)
    (hZ : (∫ x : Configuration D N L, Real.exp (-energy V x / kT)) ≠ 0) (i : Fin N)
    (g : (Fin D → ℝ) → ℝ) :
    phaseAverage (N := N) (D := D) (L := L) V kT m (fun p _ ↦ g (p i)) =
      (∫ p : Fin D → ℝ, g p * Real.exp (-(∑ k, p k ^ 2) / (2 * m * kT))) /
        ∫ p : Fin D → ℝ, Real.exp (-(∑ k, p k ^ 2) / (2 * m * kT)) := by
  sorry

/-- **The velocities are isotropic** (`IIIA:isotropic`), p. 10: the distribution of the momentum of a
particle in the plane is unchanged by every rotation. -/
theorem phaseAverage_rotation {V : ℝ → ℝ} {kT m : ℝ} (hkT : 0 < kT) (hm : 0 < m)
    (hZ : (∫ x : Configuration 2 N L, Real.exp (-energy V x / kT)) ≠ 0) (i : Fin N)
    (g : (Fin 2 → ℝ) → ℝ) (θ : ℝ) :
    phaseAverage (N := N) (D := 2) (L := L) V kT m (fun p _ ↦ g
        ![Real.cos θ * p i 0 - Real.sin θ * p i 1, Real.sin θ * p i 0 + Real.cos θ * p i 1]) =
      phaseAverage (N := N) (D := 2) (L := L) V kT m (fun p _ ↦ g (p i)) := by
  sorry

/-- **The kinetic energy** (`IIIA:kinetic`), p. 10: in equation (10) the mean kinetic energy of `N`
particles in the plane is `N k T`. In dimension `D` it is `N D k T / 2`. -/
theorem phaseAverage_kineticEnergy {V : ℝ → ℝ} {kT m : ℝ} (hkT : 0 < kT) (hm : 0 < m)
    (hZ : (∫ x : Configuration D N L, Real.exp (-energy V x / kT)) ≠ 0) :
    phaseAverage (N := N) (D := D) (L := L) V kT m
        (fun p _ ↦ (∑ i, ∑ k, p i k ^ 2) / (2 * m)) = N * (D * kT / 2) := by
  sorry

end Metropolis1953
