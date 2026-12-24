module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Section III A: the virial theorem for rigid spheres

Rigid spheres fly freely between their collisions, in which they exchange impulses. The virial
theorem of Clausius, equation (7), is stated for this motion in a square with walls, where the
pressure is the mean force on the walls per unit of length.

The paper calls `X_i` the force that acts on the particle `i`. With this sign, `∑ X_i · r_i` is
`-2 E_kin` on the average, of which the walls contribute `-2 P A` and the internal forces
`1/2 ∑_{i ≠ j} r_ij F_ij`. The paper prints all of these with the opposite sign, in (7), in the sum
before (9) and in (9). The equation of state (10) is the same. -/

@[expose] public section

namespace Metropolis1953

open Finset Filter Topology

/-- A motion of `N` rigid spheres of diameter `d₀` and mass `m` whose centres stay in the square
`[0, ℓ]²`. It is a sequence of free flights that end with an event, in which spheres that touch each
other, or touch a wall, receive impulses. That the spheres do not overlap during the flights is not
among the conditions, since the results do not need it. -/
structure RigidMotion (N : ℕ) (d₀ m ℓ : ℝ) where
  /-- The duration of the flight after the event `k`; the motion starts with the event `0`. -/
  duration : ℕ → ℝ
  /-- The positions of the centres at the event `k`. -/
  position : ℕ → Fin N → Fin 2 → ℝ
  /-- The velocities after the event `k`. -/
  velocity : ℕ → Fin N → Fin 2 → ℝ
  /-- The magnitude of the impulse that the spheres `i` and `j` exert on each other in the
  event `k`.
-/
  impulse : ℕ → Fin N → Fin N → ℝ
  /-- The magnitude of the impulse on the sphere `i` in the event `k` from the wall where the
  coordinate `c` is zero. -/
  lowerWall : ℕ → Fin N → Fin 2 → ℝ
  /-- The magnitude of the impulse on the sphere `i` in the event `k` from the wall where the
  coordinate `c` is `ℓ`. -/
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

/-- The mean pressure until the event `K`: the impulse given to the two upper walls, divided by the
time and by the length `2 ℓ` of these walls. -/
noncomputable def pressure (K : ℕ) : ℝ :=
  (∑ k ∈ range K, ∑ i, ∑ c, M.upperWall (k + 1) i c) / (2 * ℓ * M.time K)

/-- The mean magnitude `F_ij` of the force between the spheres `i` and `j` until the event `K`. -/
noncomputable def meanForce (K : ℕ) (i j : Fin N) : ℝ :=
  (∑ k ∈ range K, M.impulse (k + 1) i j) / M.time K

/-- The time average of `∑ X_i · r_i` until the event `K` for the internal forces `X_i`. -/
noncomputable def internalVirial (K : ℕ) : ℝ :=
  (∑ k ∈ range K, ∑ i, ∑ c, (∑ j, M.impulse (k + 1) i j *
    ((M.position (k + 1) i c - M.position (k + 1) j c) / d₀)) * M.position (k + 1) i c) / M.time K

/-- The time average of `∑ X_i · r_i` until the event `K` for all the forces `X_i`, those of the
walls included. -/
noncomputable def totalVirial (K : ℕ) : ℝ :=
  (∑ k ∈ range K, ∑ i, ∑ c, (∑ j, M.impulse (k + 1) i j *
    ((M.position (k + 1) i c - M.position (k + 1) j c) / d₀) +
      M.lowerWall (k + 1) i c - M.upperWall (k + 1) i c) * M.position (k + 1) i c) / M.time K

/-- **Equation (7)** (`eq:7`), p. 9, the first equality: the forces of the walls contribute `-2 P A`
to the virial, with the area `A = ℓ²`. -/
theorem totalVirial_eq (hℓ : 0 < ℓ) (K : ℕ) :
    M.totalVirial K = -(2 * M.pressure K * ℓ ^ 2) + M.internalVirial K := by
  have hl : ∀ k i c, M.lowerWall k i c * M.position k i c = 0 := fun k i c ↦ by
    by_cases h : M.lowerWall k i c = 0
    · rw [h, zero_mul]
    · rw [M.lowerWall_contact k i c h, mul_zero]
  have hu : ∀ k i c, M.upperWall k i c * M.position k i c = M.upperWall k i c * ℓ := fun k i c ↦ by
    by_cases h : M.upperWall k i c = 0
    · rw [h, zero_mul, zero_mul]
    · rw [M.upperWall_contact k i c h]
  have hp : 2 * M.pressure K * ℓ ^ 2 =
      (∑ k ∈ range K, ∑ i, ∑ c, M.upperWall (k + 1) i c * ℓ) / M.time K := by
    simp only [pressure, ← sum_mul]
    field_simp
  rw [hp, totalVirial, internalVirial, ← neg_div, ← add_div, neg_add_eq_sub]
  simp only [← sum_sub_distrib, sub_mul, add_mul, hl, hu, add_zero]

/-- The sum of the squares of the velocities is the same after each event. -/
private theorem sum_velocity_sq (k : ℕ) :
    ∑ i, ∑ c, M.velocity k i c ^ 2 = ∑ i, ∑ c, M.velocity 0 i c ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [M.elastic, ih]

/-- From one event to the next, `∑ m v · q` changes by the virial of the impulses plus twice the
kinetic energy times the duration of the flight. -/
private theorem boundary_succ (k : ℕ) :
    ∑ i, ∑ c, (∑ j, M.impulse (k + 1) i j *
      ((M.position (k + 1) i c - M.position (k + 1) j c) / d₀) +
        M.lowerWall (k + 1) i c - M.upperWall (k + 1) i c) * M.position (k + 1) i c +
      2 * (M.duration k * (m / 2 * ∑ i, ∑ c, M.velocity k i c ^ 2)) =
    ∑ i, ∑ c, m * M.velocity (k + 1) i c * M.position (k + 1) i c -
      ∑ i, ∑ c, m * M.velocity k i c * M.position k i c := by
  rw [show 2 * (M.duration k * (m / 2 * ∑ i, ∑ c, M.velocity k i c ^ 2)) =
    (M.duration k * m) * ∑ i, ∑ c, M.velocity k i c ^ 2 by ring]
  simp only [mul_sum (s := univ) (a := M.duration k * m), ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun c _ ↦ ?_
  rw [M.recoil k i c, M.flight k i c]
  ring

/-- The quantity `∑ m v · q` is bounded, since the velocities and the positions are. -/
private theorem abs_boundary_le (k : ℕ) :
    |∑ i, ∑ c, m * M.velocity k i c * M.position k i c| ≤
      ∑ _i : Fin N, ∑ _c : Fin 2, |m| * √(∑ i, ∑ c, M.velocity 0 i c ^ 2) * ℓ := by
  refine (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ ↦
    (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun c _ ↦ ?_
  have hv : |M.velocity k i c| ≤ √(∑ i, ∑ c, M.velocity 0 i c ^ 2) := by
    refine Real.abs_le_sqrt ?_
    rw [← M.sum_velocity_sq k]
    exact (single_le_sum (f := fun c ↦ M.velocity k i c ^ 2) (fun _ _ ↦ sq_nonneg _)
      (mem_univ c)).trans (single_le_sum (f := fun i ↦ ∑ c, M.velocity k i c ^ 2)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ i))
  obtain ⟨h0, h1⟩ := M.mem_square k i c
  rw [abs_mul, abs_mul, abs_of_nonneg h0]
  gcongr

/-- **Equation (7)** (`eq:7`), p. 9, the second equality, the virial theorem of Clausius: over a
long time the mean of `∑ X_i · r_i` over all forces is `-2 E_kin`.

Departure from the paper: the theorem of Clausius is about forces that are functions of the time,
and the forces between rigid spheres are impulses. The proof here is his argument for a motion with
impulses: `∑ m v_i · r_i` is bounded, so the mean of its changes tends to zero. -/
theorem equation7 (hT : Tendsto M.time atTop atTop) :
    Tendsto (fun K ↦ M.totalVirial K + 2 * M.kineticEnergy K) atTop (𝓝 0) := by
  set G : ℕ → ℝ := fun k ↦ ∑ i, ∑ c, m * M.velocity k i c * M.position k i c
  set C : ℝ := ∑ _i : Fin N, ∑ _c : Fin 2, |m| * √(∑ i, ∑ c, M.velocity 0 i c ^ 2) * ℓ
  have hG : ∀ K, M.totalVirial K + 2 * M.kineticEnergy K = (G K - G 0) / M.time K := fun K ↦ by
    rw [totalVirial, kineticEnergy, ← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib,
      ← sum_range_sub G K]
    exact congrArg (· / M.time K) (sum_congr rfl fun k _ ↦ M.boundary_succ k)
  simp only [hG]
  refine squeeze_zero_norm' (a := fun K ↦ (C + C) / M.time K) ?_ (tendsto_const_nhds.div_atTop hT)
  filter_upwards [hT.eventually_gt_atTop 0] with K hK
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hK]
  gcongr
  exact (abs_sub _ _).trans (add_le_add (M.abs_boundary_le K) (M.abs_boundary_le 0))

/-- In each event the impulses between the spheres have the virial `1/2 ∑_i ∑_j d₀ J_ij`. -/
private theorem event_virial (hd : 0 < d₀) (k : ℕ) :
    ∑ i, ∑ c, (∑ j, M.impulse k i j * ((M.position k i c - M.position k j c) / d₀)) *
      M.position k i c = 1 / 2 * ∑ i, ∑ j, d₀ * M.impulse k i j := by
  -- the sum is `∑_i ∑_j a i j` with `a i j = J_ij (q_i - q_j) · q_i / d₀`
  let a : Fin N → Fin N → ℝ := fun i j ↦
    ∑ c, M.impulse k i j * ((M.position k i c - M.position k j c) / d₀) * M.position k i c
  have h1 : ∑ i, ∑ c, (∑ j, M.impulse k i j * ((M.position k i c - M.position k j c) / d₀)) *
      M.position k i c = ∑ i, ∑ j, a i j := by
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [sum_mul]
    exact sum_comm
  have h2 : ∀ i j, a i j + a j i = d₀ * M.impulse k i j := fun i j ↦ by
    have h : a i j + a j i =
        M.impulse k i j * (∑ c, (M.position k i c - M.position k j c) ^ 2) / d₀ := by
      simp only [a, M.impulse_symm k j i, ← sum_add_distrib, mul_sum, sum_div]
      exact sum_congr rfl fun c _ ↦ by ring
    rw [h]
    by_cases h0 : M.impulse k i j = 0
    · simp [h0]
    · have hc := M.contact k i j h0
      rw [Real.sqrt_eq_iff_mul_self_eq (sum_nonneg fun _ _ ↦ sq_nonneg _) hd.le] at hc
      rw [hc]
      field_simp
  have h3 : ∑ i, ∑ j, a i j + ∑ i, ∑ j, a i j = ∑ i, ∑ j, d₀ * M.impulse k i j := by
    nth_rewrite 2 [sum_comm]
    simp only [← sum_add_distrib, h2]
  rw [h1, ← h3]
  ring

/-- **The internal virial** (`eq:9`), p. 10: the sum of `X_i · r_i` over the internal forces is
`1/2 ∑_i ∑_{j ≠ i} r_ij F_ij`, and `r_ij = d₀` in every collision. -/
theorem internalVirial_eq (hd : 0 < d₀) (K : ℕ) :
    M.internalVirial K = 1 / 2 * ∑ i, ∑ j with j ≠ i, d₀ * M.meanForce K i j := by
  have h : ∀ i, ∑ j with j ≠ i, d₀ * M.meanForce K i j = ∑ j, d₀ * M.meanForce K i j := fun i ↦
    sum_subset (filter_subset _ _) fun j _ hj ↦ by
      obtain rfl : j = i := by simpa using hj
      simp [meanForce, M.impulse_self]
  simp only [internalVirial, M.event_virial hd, h]
  simp only [meanForce, mul_div_assoc', ← sum_div, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_comm

/-- **Equation (10) for the motion** (`eq:10`), p. 10, the first equality. The hypothesis `h8` is
equation (8): over a long time the mean force on each sphere is `∑_j F_ij = m v² π d₀ n`, with the
mean square `v²` of the velocity. That the number `n` in it is the average density of the other
particles at the surface of a sphere, on the whole circle of radius `d₀` around its centre, is the
paper's argument on the collisions (`equation8`), which is about averages and not about one motion.
Then over a long time the pressure tends to a limit `P` with `P A = E_kin (1 + π d₀² n / 2)`, where
`A = ℓ²` is the area of the square in which the centres move. For the canonical ensemble in the
periodic square, `Metropolis1953.equation10` has `P A = N kT (1 + π d₀² n / 2)`, where `n` is the
limit of `densityNearContact`, the density for the area of the full ring in the Euclidean plane. -/
theorem equation10 (hd : 0 < d₀) (hℓ : 0 < ℓ) (hT : Tendsto M.time atTop atTop) {Ekin v2 n : ℝ}
    (hE : Ekin = N * m * v2 / 2) (hkin : Tendsto M.kineticEnergy atTop (𝓝 Ekin))
    (h8 : ∀ i, Tendsto (fun K ↦ ∑ j with j ≠ i, M.meanForce K i j) atTop
      (𝓝 (m * v2 * Real.pi * d₀ * n))) :
    Tendsto (fun K ↦ M.pressure K * ℓ ^ 2) atTop
      (𝓝 (Ekin * (1 + Real.pi * d₀ ^ 2 * n / 2))) := by
  -- the limit of the internal virial, equation (9)
  have h9 : Tendsto M.internalVirial atTop (𝓝 (Ekin * (Real.pi * d₀ ^ 2 * n))) := by
    have h : Tendsto (fun K ↦ 1 / 2 * ∑ i, d₀ * ∑ j with j ≠ i, M.meanForce K i j) atTop
        (𝓝 (1 / 2 * ∑ _i : Fin N, d₀ * (m * v2 * Real.pi * d₀ * n))) :=
      (tendsto_finsetSum _ fun i _ ↦ (h8 i).const_mul d₀).const_mul _
    convert h using 1
    · ext K
      simp only [M.internalVirial_eq hd, mul_sum]
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hE]
      ring_nf
  -- equation (7) with the two expressions of the virial
  have h7 := M.equation7 hT
  simp only [M.totalVirial_eq hℓ] at h7
  have h := ((h9.add (hkin.const_mul 2)).sub h7).div_const 2
  convert h using 1
  · ext K
    ring
  · congr 1
    ring

end RigidMotion

end Metropolis1953
