module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Section III A: the virial theorem for rigid spheres

Rigid spheres fly freely between their collisions, in which they exchange impulses. The virial theorem
of Clausius, equation (7), is stated for this motion in a square with walls, where the pressure is the
mean force on the walls per unit of length.

The paper calls `X_i` the force that acts on the particle `i`. With this sign, `∑ X_i · r_i` is
`-2 E_kin` on the average, and the internal part is `1/2 ∑_{i ≠ j} r_ij F_ij`; in (7), and in the sum
before (9), both signs are reversed. The equation of state (10) is the same. -/

@[expose] public section

namespace Metropolis1953

open Finset Filter Topology

/-- A motion of `N` rigid spheres of diameter `d₀` and mass `m` whose centres stay in the square
`[0, ℓ]²`. It is a sequence of free flights that end with an event, in which spheres that touch each
other, or touch a wall, receive impulses. -/
structure RigidMotion (N : ℕ) (d₀ m ℓ : ℝ) where
  /-- The duration of the flight after the event `k`; the motion starts with the event `0`. -/
  duration : ℕ → ℝ
  /-- The positions of the centres at the event `k`. -/
  position : ℕ → Fin N → Fin 2 → ℝ
  /-- The velocities after the event `k`. -/
  velocity : ℕ → Fin N → Fin 2 → ℝ
  /-- The magnitude of the impulse that the spheres `i` and `j` exert on each other in the event `k`. -/
  impulse : ℕ → Fin N → Fin N → ℝ
  /-- The magnitude of the impulse on the sphere `i` in the event `k` from the wall where the coordinate
  `c` is zero. -/
  lowerWall : ℕ → Fin N → Fin 2 → ℝ
  /-- The magnitude of the impulse on the sphere `i` in the event `k` from the wall where the coordinate
  `c` is `ℓ`. -/
  upperWall : ℕ → Fin N → Fin 2 → ℝ
  duration_nonneg : ∀ k, 0 ≤ duration k
  mem_square : ∀ k i c, position k i c ∈ Set.Icc 0 ℓ
  /-- Between the events the spheres move with constant velocities. -/
  flight : ∀ k i c, position (k + 1) i c = position k i c + duration k * velocity k i c
  /-- The impulses change the momenta. Those between two spheres have the direction of the line of
  centres. -/
  recoil : ∀ k i c, m * velocity (k + 1) i c = m * velocity k i c +
    ∑ j, impulse (k + 1) i j * ((position (k + 1) i c - position (k + 1) j c) / d₀) +
    lowerWall (k + 1) i c - upperWall (k + 1) i c
  impulse_nonneg : ∀ k i j, 0 ≤ impulse k i j
  impulse_symm : ∀ k i j, impulse k i j = impulse k j i
  impulse_self : ∀ k i, impulse k i i = 0
  /-- Only spheres that touch each other exchange an impulse. -/
  contact : ∀ k i j, impulse k i j ≠ 0 → √(∑ c, (position k i c - position k j c) ^ 2) = d₀
  lowerWall_nonneg : ∀ k i c, 0 ≤ lowerWall k i c
  upperWall_nonneg : ∀ k i c, 0 ≤ upperWall k i c
  lowerWall_contact : ∀ k i c, lowerWall k i c ≠ 0 → position k i c = 0
  upperWall_contact : ∀ k i c, upperWall k i c ≠ 0 → position k i c = ℓ
  /-- The collisions are elastic. -/
  elastic : ∀ k, ∑ i, ∑ c, velocity (k + 1) i c ^ 2 = ∑ i, ∑ c, velocity k i c ^ 2

namespace RigidMotion

variable {N : ℕ} {d₀ m ℓ : ℝ} (M : RigidMotion N d₀ m ℓ)

/-- The time of the event `K`. -/
noncomputable def time (K : ℕ) : ℝ := ∑ k ∈ range K, M.duration k

/-- The mean kinetic energy until the event `K`. -/
noncomputable def kineticEnergy (K : ℕ) : ℝ :=
  (∑ k ∈ range K, M.duration k * (m / 2 * ∑ i, ∑ c, M.velocity k i c ^ 2)) / M.time K

/-- The mean pressure until the event `K`: the impulse given to the two upper walls, divided by the time
and by the length `2 ℓ` of these walls. -/
noncomputable def pressure (K : ℕ) : ℝ :=
  (∑ k ∈ range K, ∑ i, ∑ c, M.upperWall (k + 1) i c) / (2 * ℓ * M.time K)

/-- The mean magnitude `F_ij` of the force between the spheres `i` and `j` until the event `K`. -/
noncomputable def meanForce (K : ℕ) (i j : Fin N) : ℝ :=
  (∑ k ∈ range K, M.impulse (k + 1) i j) / M.time K

/-- The time average of `∑ X_i · r_i` until the event `K` for the internal forces `X_i`. -/
noncomputable def internalVirial (K : ℕ) : ℝ :=
  (∑ k ∈ range K, ∑ i, ∑ c, (∑ j, M.impulse (k + 1) i j *
    ((M.position (k + 1) i c - M.position (k + 1) j c) / d₀)) * M.position (k + 1) i c) / M.time K

/-- The time average of `∑ X_i · r_i` until the event `K` for all the forces `X_i`, those of the walls
included. -/
noncomputable def totalVirial (K : ℕ) : ℝ :=
  (∑ k ∈ range K, ∑ i, ∑ c, (∑ j, M.impulse (k + 1) i j *
    ((M.position (k + 1) i c - M.position (k + 1) j c) / d₀) +
      M.lowerWall (k + 1) i c - M.upperWall (k + 1) i c) * M.position (k + 1) i c) / M.time K

/-- **Equation (7)** (`eq:7`), p. 9, the first equality: the forces of the walls contribute `-2 P A` to
the virial, with the area `A = ℓ²`. -/
theorem totalVirial_eq (hℓ : 0 < ℓ) (K : ℕ) :
    M.totalVirial K = -(2 * M.pressure K * ℓ ^ 2) + M.internalVirial K := by
  sorry

/-- **Equation (7)** (`eq:7`), p. 9, the second equality, the virial theorem of Clausius: over a long
time the mean of `∑ X_i · r_i` over all forces is `-2 E_kin`. -/
theorem equation7 (hT : Tendsto M.time atTop atTop) :
    Tendsto (fun K ↦ M.totalVirial K + 2 * M.kineticEnergy K) atTop (𝓝 0) := by
  sorry

/-- **The internal virial** (`eq:9`), p. 10: the sum of `X_i · r_i` over the internal forces is
`1/2 ∑_i ∑_{j ≠ i} r_ij F_ij`, and `r_ij = d₀` in every collision. -/
theorem internalVirial_eq (hd : 0 < d₀) (K : ℕ) :
    M.internalVirial K = 1 / 2 * ∑ i, ∑ j with j ≠ i, d₀ * M.meanForce K i j := by
  sorry

/-- **Equation (10) for the motion** (`eq:10`), p. 10. If the mean force on each sphere is given by
equation (8), `∑_j F_ij = m v² π d₀ n` with the mean square `v²` of the velocity, then over a long time
`P A = E_kin (1 + π d₀² n / 2)`. -/
theorem equation10 (hd : 0 < d₀) (hℓ : 0 < ℓ) (hT : Tendsto M.time atTop atTop) {P Ekin v2 n : ℝ}
    (hP : Tendsto M.pressure atTop (𝓝 P)) (hE : Ekin = N * m * v2 / 2)
    (hkin : Tendsto M.kineticEnergy atTop (𝓝 Ekin))
    (h8 : ∀ i, Tendsto (fun K ↦ ∑ j with j ≠ i, M.meanForce K i j) atTop
      (𝓝 (m * v2 * Real.pi * d₀ * n))) :
    P * ℓ ^ 2 = Ekin * (1 + Real.pi * d₀ ^ 2 * n / 2) := by
  sorry

end RigidMotion

end Metropolis1953
