/-! ## Module 100: Topological Electrical Cloaking, Calderón Dirichlet-to-Neumann (`DtN`) Boundary Indistinguishability, & Passive Positive-Resistor Invisible Circuit Cages -/

section ElectricalCloakingCalderonDirichletToNeumannInvisibilityTopologyModule

variable {F : Type u} [OrderedField F]

/-! ### Section 100.1: Foundational Finite-Sum, Inner-Product, & Quotient Algebra Helpers -/
/-- Right-distributivity of scalar multiplication over `finSum`. -/
private theorem m100_finSum_mul (n : Nat) (f : Fin n → F) (c : F) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  rw [mul_comm, mul_finSum]; exact finSum_congr (fun i => mul_comm c (f i))
/-- Symmetry of the discrete Euclidean inner product `dot`. -/
private theorem m100_dot_comm {n : Nat} (x y : Fin n → F) : dot x y = dot y x :=
  finSum_congr (fun k => mul_comm (x k) (y k))
/-- Left-linearity (addition) of `dot`. -/
private theorem m100_dot_add_left {n : Nat} (x y z : Fin n → F) :
    dot (fun k => x k + y k) z = dot x z + dot y z := by
  unfold dot; rw [← finSum_add]; exact finSum_congr (fun k => add_mul (x k) (y k) (z k))
/-- Right-linearity (addition) of `dot`. -/
private theorem m100_dot_add_right {n : Nat} (x y z : Fin n → F) :
    dot x (fun k => y k + z k) = dot x y + dot x z := by
  unfold dot; rw [← finSum_add]; exact finSum_congr (fun k => mul_add (x k) (y k) (z k))
/-- Right-linearity (subtraction) of `dot`. -/
private theorem m100_dot_sub_right {n : Nat} (x y z : Fin n → F) :
    dot x (fun k => y k - z k) = dot x y - dot x z := by
  unfold dot; rw [← finSum_sub]; exact finSum_congr (fun k => mul_sub (x k) (y k) (z k))
/-- Addition of fractions over a common denominator in `OrderedField F`. -/
private theorem m100_div_add_div_same (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]
/-- Subtraction of fractions over a common denominator in `OrderedField F`. -/
private theorem m100_div_sub_div_same (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]
/-- Associativity of multiplication with division `a * (b / c) = (a * b) / c`. -/
private theorem m100_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]

/-! ### Section 100.2: Calderón Boundary Tomography on 3-Port Boundary Triangles vs. Hidden-Interior Y-Stars -/
/-- Three-component boundary potential or boundary current vector `(v₁, v₂, v₃) ∈ F³`. -/
structure m100_Vec3 (F : Type u) where
  v1 : F
  v2 : F
  v3 : F
/-- Three-terminal `Δ`-triangle resistive network with zero hidden interior nodes. -/
structure m100_TriangleBoundaryNetwork (F : Type u) where
  g12 : F
  g23 : F
  g31 : F
/-- Four-node `Y`-star resistive network with `1` hidden interior node `v₀` and star conductances `(G₁, G₂, G₃)`. -/
structure m100_StarInteriorNetwork (F : Type u) where
  G1 : F
  G2 : F
  G3 : F
/-- First Betti cyclomatic loop number `β₁ = E - V + 1` of a connected circuit graph. -/
def m100_betti1Connected (V E : Nat) : Nat := (E + 1) - V
/-- Boundary inner product `⟨u, w⟩ = u₁ w₁ + u₂ w₂ + u₃ w₃` on `F³`. -/
def m100_vec3Dot (u w : m100_Vec3 F) : F := (u.v1 * w.v1 + u.v2 * w.v2) + u.v3 * w.v3
/-- Exact `3 × 3` Dirichlet-to-Neumann (`DtN`) boundary response operator `Λ_Δ(v) = (I₁, I₂, I₃)` of a pure boundary triangle. -/
def m100_triangleDtN (net : m100_TriangleBoundaryNetwork F) (v : m100_Vec3 F) : m100_Vec3 F :=
  { v1 := net.g12 * (v.v1 - v.v2) + net.g31 * (v.v1 - v.v3)
    v2 := net.g12 * (v.v2 - v.v1) + net.g23 * (v.v2 - v.v3)
    v3 := net.g31 * (v.v3 - v.v1) + net.g23 * (v.v3 - v.v2) }
/-- Total branch Joule power dissipated by the `Δ`-triangle under boundary potentials `v`. -/
def m100_trianglePower (net : m100_TriangleBoundaryNetwork F) (v : m100_Vec3 F) : F :=
  (net.g12 * sq (v.v1 - v.v2) + net.g23 * sq (v.v2 - v.v3)) + net.g31 * sq (v.v3 - v.v1)
/-- Canonical Dirichlet boundary probe basis vector `e₁ = (1, 0, 0)`. -/
def m100_probeE1 : m100_Vec3 F := { v1 := 1, v2 := 0, v3 := 0 }
/-- Canonical Dirichlet boundary probe basis vector `e₂ = (0, 1, 0)`. -/
def m100_probeE2 : m100_Vec3 F := { v1 := 0, v2 := 1, v3 := 0 }
/-- Global KCL boundary current conservation `(I₁ + I₂) + I₃ = 0` for the 3-port triangle `DtN` map. -/
theorem m100_triangle_dtn_charge_conservation (net : m100_TriangleBoundaryNetwork F) (v : m100_Vec3 F) :
    ((m100_triangleDtN net v).v1 + (m100_triangleDtN net v).v2) + (m100_triangleDtN net v).v3 = 0 := by
  unfold m100_triangleDtN; dsimp
  have h12 : net.g12 * (v.v2 - v.v1) = -(net.g12 * (v.v1 - v.v2)) := by rw [← neg_sub v.v1 v.v2, mul_neg]
  have h31 : net.g31 * (v.v3 - v.v1) = -(net.g31 * (v.v1 - v.v3)) := by rw [← neg_sub v.v1 v.v3, mul_neg]
  have h23 : net.g23 * (v.v3 - v.v2) = -(net.g23 * (v.v2 - v.v3)) := by rw [← neg_sub v.v2 v.v3, mul_neg]
  rw [h12, h31, h23]
  let a := net.g12 * (v.v1 - v.v2); let b := net.g31 * (v.v1 - v.v3); let c := net.g23 * (v.v2 - v.v3)
  change ((a + b) + ((-a) + c)) + ((-b) + (-c)) = 0
  rw [add_add_add_comm a b (-a) c, add_neg_cancel a, zero_add, add_add_add_comm b c (-b) (-c), add_neg_cancel b, add_neg_cancel c, add_zero]
/-- Exact Green-Dirichlet boundary work identity `⟨v, Λ_Δ(v)⟩ = P_Δ(v)` for a 3-port triangle. -/
theorem m100_triangle_dtn_power_identity (net : m100_TriangleBoundaryNetwork F) (v : m100_Vec3 F) :
    m100_vec3Dot v (m100_triangleDtN net v) = m100_trianglePower net v := by
  unfold m100_vec3Dot m100_triangleDtN m100_trianglePower sq; dsimp
  have pair_id : ∀ (g a b : F), a * (g * (a - b)) + b * (g * (b - a)) = g * ((a - b) * (a - b)) := by
    intro g a b
    have hneg : g * (b - a) = -(g * (a - b)) := by rw [← neg_sub a b, mul_neg]
    rw [hneg, mul_neg b (g * (a - b)), ← sub_eq_add_neg, ← sub_mul a b (g * (a - b)), ← mul_assoc (a - b) g (a - b), mul_comm (a - b) g, mul_assoc]
  rw [mul_add v.v1, mul_add v.v2, mul_add v.v3]
  let p12 := v.v1 * (net.g12 * (v.v1 - v.v2)); let p13 := v.v1 * (net.g31 * (v.v1 - v.v3))
  let p21 := v.v2 * (net.g12 * (v.v2 - v.v1)); let p23 := v.v2 * (net.g23 * (v.v2 - v.v3))
  let p31 := v.v3 * (net.g31 * (v.v3 - v.v1)); let p32 := v.v3 * (net.g23 * (v.v3 - v.v2))
  change ((p12 + p13) + (p21 + p23)) + (p31 + p32) = _
  have hrearr : ((p12 + p13) + (p21 + p23)) + (p31 + p32) = ((p12 + p21) + (p23 + p32)) + (p31 + p13) := by
    rw [add_add_add_comm p12 p13 p21 p23, add_comm p13 p23, add_comm p31 p32,
        add_assoc (p12 + p21) (p23 + p13) (p32 + p31), add_add_add_comm p23 p13 p32 p31,
        add_comm p13 p31, ← add_assoc (p12 + p21) (p23 + p32) (p31 + p13)]
  rw [hrearr, pair_id net.g12 v.v1 v.v2, pair_id net.g23 v.v2 v.v3, pair_id net.g31 v.v3 v.v1]
/-- Direct off-diagonal Calderón reconstruction formulas extracting `(g₁₂, g₂₃, g₃₁)` from Dirichlet probes. -/
theorem m100_triangle_dtn_probe_tomography (net : m100_TriangleBoundaryNetwork F) :
    -((m100_triangleDtN net m100_probeE1).v2) = net.g12 ∧
    -((m100_triangleDtN net m100_probeE2).v3) = net.g23 ∧
    -((m100_triangleDtN net m100_probeE1).v3) = net.g31 := by
  unfold m100_triangleDtN m100_probeE1 m100_probeE2; dsimp
  have hz : (0 : F) - 1 = -1 := by rw [sub_eq_add_neg, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [hz, sub_self, mul_zero, add_zero, mul_neg, mul_one, neg_neg]
  · rw [sub_self, hz, mul_zero, zero_add, mul_neg, mul_one, neg_neg]
  · rw [hz, sub_self, mul_zero, add_zero, mul_neg, mul_one, neg_neg]
/-- **Flagship Theorem 1 (`invented_m100_calderon_three_boundary_triangle_unique_conductance_recovery`)**: For any 3-terminal boundary triangle `(g₁₂, g₂₃, g₃₁)` with NO hidden interior nodes, equality of the `3 × 3` Dirichlet-to-Neumann (`DtN`) maps `∀ v, Λ_A(v) = Λ_B(v)` uniquely recovers all three conductances! -/
theorem invented_m100_calderon_three_boundary_triangle_unique_conductance_recovery (netA netB : m100_TriangleBoundaryNetwork F)
    (h_dtn_eq : ∀ v : m100_Vec3 F, m100_triangleDtN netA v = m100_triangleDtN netB v) :
    netA.g12 = netB.g12 ∧ netA.g23 = netB.g23 ∧ netA.g31 = netB.g31 ∧ netA = netB := by
  have hA := m100_triangle_dtn_probe_tomography netA
  have hB := m100_triangle_dtn_probe_tomography netB
  have hg12 : netA.g12 = netB.g12 := by rw [← hA.1, ← hB.1, h_dtn_eq m100_probeE1]
  have hg23 : netA.g23 = netB.g23 := by rw [← hA.2.1, ← hB.2.1, h_dtn_eq m100_probeE2]
  have hg31 : netA.g31 = netB.g31 := by rw [← hA.2.2, ← hB.2.2, h_dtn_eq m100_probeE1]
  have hnet : netA = netB := by
    cases netA; cases netB; dsimp at hg12 hg23 hg31; rw [hg12, hg23, hg31]
  exact ⟨hg12, hg23, hg31, hnet⟩
/-- Total star-hub conductance sum `G_sum = G₁ + G₂ + G₃` of a 4-node `Y`-star network. -/
def m100_starConductanceSum (s : m100_StarInteriorNetwork F) : F := (s.G1 + s.G2) + s.G3
/-- Equilibrium interior hub potential `v₀ = (G₁ v₁ + G₂ v₂ + G₃ v₃) / (G₁ + G₂ + G₃)`. -/
def m100_starInteriorPotential (s : m100_StarInteriorNetwork F) (v : m100_Vec3 F) : F :=
  ((s.G1 * v.v1 + s.G2 * v.v2) + s.G3 * v.v3) / m100_starConductanceSum s
/-- Boundary Dirichlet-to-Neumann (`DtN`) current response `Λ_Y(v)` of the 4-node `Y`-star. -/
def m100_starDtN (s : m100_StarInteriorNetwork F) (v : m100_Vec3 F) : m100_Vec3 F :=
  let v0 := m100_starInteriorPotential s v
  { v1 := s.G1 * (v.v1 - v0), v2 := s.G2 * (v.v2 - v0), v3 := s.G3 * (v.v3 - v0) }
/-- Total Joule power dissipated across the three interior branches of the `Y`-star. -/
def m100_starPower (s : m100_StarInteriorNetwork F) (v : m100_Vec3 F) : F :=
  let v0 := m100_starInteriorPotential s v
  (s.G1 * sq (v.v1 - v0) + s.G2 * sq (v.v2 - v0)) + s.G3 * sq (v.v3 - v0)
/-- Kennelly-Kron `Y → Δ` Schur-complement dual boundary triangle `g_ij = (G_i · G_j) / (G₁ + G₂ + G₃)`. -/
def m100_starToTriangleCloakDual (s : m100_StarInteriorNetwork F) : m100_TriangleBoundaryNetwork F :=
  let Gsum := m100_starConductanceSum s
  { g12 := (s.G1 * s.G2) / Gsum, g23 := (s.G2 * s.G3) / Gsum, g31 := (s.G3 * s.G1) / Gsum }
/-- Unique interior KCL equilibrium at the hidden hub node `v₀` of the 4-node `Y`-star. -/
theorem m100_star_interior_kcl_equilibrium (s : m100_StarInteriorNetwork F) (v : m100_Vec3 F) (hG : m100_starConductanceSum s ≠ 0) :
    let v0 := m100_starInteriorPotential s v
    (s.G1 * (v0 - v.v1) + s.G2 * (v0 - v.v2)) + s.G3 * (v0 - v.v3) = 0 ∧
    ∀ u : F, (s.G1 * (u - v.v1) + s.G2 * (u - v.v2)) + s.G3 * (u - v.v3) = 0 → u = v0 := by
  dsimp
  have hlin : ∀ u : F, (s.G1 * (u - v.v1) + s.G2 * (u - v.v2)) + s.G3 * (u - v.v3) =
      u * m100_starConductanceSum s - ((s.G1 * v.v1 + s.G2 * v.v2) + s.G3 * v.v3) := by
    intro u; unfold m100_starConductanceSum
    rw [mul_sub, mul_sub, mul_sub, sub_add_sub_comm (s.G1 * u) (s.G1 * v.v1) (s.G2 * u) (s.G2 * v.v2), sub_add_sub_comm, ← add_mul, ← add_mul, mul_comm ((s.G1 + s.G2) + s.G3) u]
  refine ⟨?_, ?_⟩
  · rw [hlin]; unfold m100_starInteriorPotential; rw [div_mul_cancel _ hG, sub_self]
  · intro u hu; rw [hlin] at hu; apply eq_of_mul_right_cancel hG
    unfold m100_starInteriorPotential; rw [sub_eq_zero_iff.mp hu, div_mul_cancel _ hG]
/-- Total 3-branch interior Joule dissipation of a `Y`-star equals external boundary work `⟨v, Λ_Y(v)⟩`. -/
theorem m100_star_power_equals_boundary_work (s : m100_StarInteriorNetwork F) (v : m100_Vec3 F) (hG : m100_starConductanceSum s ≠ 0) :
    m100_starPower s v = m100_vec3Dot v (m100_starDtN s v) := by
  unfold m100_starPower m100_vec3Dot m100_starDtN sq; dsimp
  let v0 := m100_starInteriorPotential s v
  have hkcl := (m100_star_interior_kcl_equilibrium s v hG).1
  have hkcl_neg : (s.G1 * (v.v1 - v0) + s.G2 * (v.v2 - v0)) + s.G3 * (v.v3 - v0) = 0 := by
    have h1 : s.G1 * (v.v1 - v0) = -(s.G1 * (v0 - v.v1)) := by rw [← neg_sub v0 v.v1, mul_neg]
    have h2 : s.G2 * (v.v2 - v0) = -(s.G2 * (v0 - v.v2)) := by rw [← neg_sub v0 v.v2, mul_neg]
    have h3 : s.G3 * (v.v3 - v0) = -(s.G3 * (v0 - v.v3)) := by rw [← neg_sub v0 v.v3, mul_neg]
    rw [h1, h2, h3, ← neg_add, ← neg_add, hkcl, neg_zero]
  have branch_split : ∀ (G vk : F), G * ((vk - v0) * (vk - v0)) = vk * (G * (vk - v0)) - (G * (vk - v0)) * v0 := by
    intro G vk; rw [← mul_assoc G (vk - v0) (vk - v0), mul_sub (G * (vk - v0)) vk v0, mul_comm (G * (vk - v0)) vk]
  change (s.G1 * ((v.v1 - v0) * (v.v1 - v0)) + s.G2 * ((v.v2 - v0) * (v.v2 - v0))) + s.G3 * ((v.v3 - v0) * (v.v3 - v0)) =
         (v.v1 * (s.G1 * (v.v1 - v0)) + v.v2 * (s.G2 * (v.v2 - v0))) + v.v3 * (s.G3 * (v.v3 - v0))
  rw [branch_split s.G1 v.v1, branch_split s.G2 v.v2, branch_split s.G3 v.v3, sub_add_sub_comm, sub_add_sub_comm, ← add_mul, ← add_mul, hkcl_neg, zero_mul, sub_zero]
/-- **Flagship Theorem 2 (`invented_m100_calderon_topological_nonuniqueness_star_vs_triangle_dtn_indistinguishability`)**: A `4`-node, `3`-edge `Y`-star topology (`1` hidden interior node `v₀` with `G₁, G₂, G₃ > 0`, `β₁ = 0` cycles) and its Kron-dual `3`-node, `3`-edge `Δ`-triangle (`0` interior nodes, `g_ij = (G_i G_j)/G_sum > 0`, `β₁ = 1` cycle) produce **100% IDENTICAL `3 × 3` DtN boundary currents AND identical dissipated power for ALL `v ∈ F³`**! -/
theorem invented_m100_calderon_topological_nonuniqueness_star_vs_triangle_dtn_indistinguishability (s : m100_StarInteriorNetwork F)
    (hG1 : (0 : F) < s.G1) (hG2 : (0 : F) < s.G2) (hG3 : (0 : F) < s.G3) :
    let tri := m100_starToTriangleCloakDual s
    ((0 : F) < tri.g12 ∧ (0 : F) < tri.g23 ∧ (0 : F) < tri.g31) ∧
    (m100_betti1Connected 4 3 = 0 ∧ m100_betti1Connected 3 3 = 1 ∧
      m100_betti1Connected 4 3 ≠ m100_betti1Connected 3 3) ∧
    (∀ v : m100_Vec3 F, m100_starDtN s v = m100_triangleDtN tri v) ∧
    (∀ v : m100_Vec3 F, m100_starPower s v = m100_trianglePower tri v) := by
  dsimp
  have hGsum_pos : (0 : F) < m100_starConductanceSum s := add_pos (add_pos hG1 hG2) hG3
  have hGsum_ne : m100_starConductanceSum s ≠ 0 := ne_of_gt hGsum_pos
  have hpos12 := div_pos (OrderedField.mul_pos hG1 hG2) hGsum_pos
  have hpos23 := div_pos (OrderedField.mul_pos hG2 hG3) hGsum_pos
  have hpos31 := div_pos (OrderedField.mul_pos hG3 hG1) hGsum_pos
  have branch_id : ∀ (Ga Gb Gc va vb vc Gsum : F), Gsum = (Ga + Gb) + Gc → Gsum ≠ 0 →
      Ga * (va - ((Ga * va + Gb * vb) + Gc * vc) / Gsum) =
        ((Ga * Gb) / Gsum) * (va - vb) + ((Gc * Ga) / Gsum) * (va - vc) := by
    intro Ga Gb Gc va vb vc Gsum hsum hne; apply eq_of_mul_right_cancel hne
    have h_lhs : (Ga * (va - ((Ga * va + Gb * vb) + Gc * vc) / Gsum)) * Gsum =
        (Ga * Gb) * (va - vb) + (Gc * Ga) * (va - vc) := by
      calc (Ga * (va - ((Ga * va + Gb * vb) + Gc * vc) / Gsum)) * Gsum
        _ = Ga * (((Ga * va + Gb * va) + Gc * va) - ((Ga * va + Gb * vb) + Gc * vc)) := by
            rw [mul_assoc, sub_mul, div_mul_cancel _ hne, hsum, mul_add va (Ga + Gb) Gc, mul_add va Ga Gb, mul_comm va Ga, mul_comm va Gb, mul_comm va Gc]
        _ = (Ga * Gb) * (va - vb) + (Gc * Ga) * (va - vc) := by
            rw [← sub_add_sub_comm (Ga * va + Gb * va) (Ga * va + Gb * vb) (Gc * va) (Gc * vc),
                ← sub_add_sub_comm (Ga * va) (Ga * va) (Gb * va) (Gb * vb),
                sub_self, zero_add, ← mul_sub, ← mul_sub, mul_add,
                ← mul_assoc Ga Gb, ← mul_assoc Ga Gc, mul_comm Ga Gc]
    have h_rhs : (((Ga * Gb) / Gsum) * (va - vb) + ((Gc * Ga) / Gsum) * (va - vc)) * Gsum =
        (Ga * Gb) * (va - vb) + (Gc * Ga) * (va - vc) := by
      rw [add_mul,
          mul_assoc ((Ga * Gb) / Gsum) (va - vb) Gsum, mul_comm (va - vb) Gsum,
          ← mul_assoc ((Ga * Gb) / Gsum) Gsum (va - vb), div_mul_cancel _ hne,
          mul_assoc ((Gc * Ga) / Gsum) (va - vc) Gsum, mul_comm (va - vc) Gsum,
          ← mul_assoc ((Gc * Ga) / Gsum) Gsum (va - vc), div_mul_cancel _ hne]
    exact h_lhs.trans h_rhs.symm
  have hdtn : ∀ v : m100_Vec3 F, m100_starDtN s v = m100_triangleDtN (m100_starToTriangleCloakDual s) v := by
    intro v; unfold m100_starDtN m100_triangleDtN m100_starToTriangleCloakDual m100_starInteriorPotential; dsimp
    have hc1 := branch_id s.G1 s.G2 s.G3 v.v1 v.v2 v.v3 (m100_starConductanceSum s) rfl hGsum_ne
    have hsum2 : m100_starConductanceSum s = (s.G2 + s.G3) + s.G1 := by
      unfold m100_starConductanceSum; rw [add_assoc s.G1 s.G2 s.G3, add_comm s.G1 (s.G2 + s.G3)]
    have hnum2 : (s.G1 * v.v1 + s.G2 * v.v2) + s.G3 * v.v3 = (s.G2 * v.v2 + s.G3 * v.v3) + s.G1 * v.v1 := by
      rw [add_assoc (s.G1 * v.v1), add_comm (s.G1 * v.v1)]
    have hc2 : s.G2 * (v.v2 - ((s.G1 * v.v1 + s.G2 * v.v2) + s.G3 * v.v3) / m100_starConductanceSum s) =
        ((s.G1 * s.G2) / m100_starConductanceSum s) * (v.v2 - v.v1) +
          ((s.G2 * s.G3) / m100_starConductanceSum s) * (v.v2 - v.v3) := by
      rw [hnum2, branch_id s.G2 s.G3 s.G1 v.v2 v.v3 v.v1 (m100_starConductanceSum s) hsum2 hGsum_ne, add_comm]
    have hsum3 : m100_starConductanceSum s = (s.G3 + s.G1) + s.G2 := by
      unfold m100_starConductanceSum; rw [add_comm (s.G1 + s.G2) s.G3, ← add_assoc s.G3 s.G1 s.G2]
    have hnum3 : (s.G1 * v.v1 + s.G2 * v.v2) + s.G3 * v.v3 = (s.G3 * v.v3 + s.G1 * v.v1) + s.G2 * v.v2 := by
      rw [add_comm (s.G1 * v.v1 + s.G2 * v.v2) (s.G3 * v.v3), ← add_assoc (s.G3 * v.v3)]
    have hc3 : s.G3 * (v.v3 - ((s.G1 * v.v1 + s.G2 * v.v2) + s.G3 * v.v3) / m100_starConductanceSum s) =
        ((s.G3 * s.G1) / m100_starConductanceSum s) * (v.v3 - v.v1) +
          ((s.G2 * s.G3) / m100_starConductanceSum s) * (v.v3 - v.v2) := by
      rw [hnum3]; exact branch_id s.G3 s.G1 s.G2 v.v3 v.v1 v.v2 (m100_starConductanceSum s) hsum3 hGsum_ne
    rw [hc1, hc2, hc3]
  have hpow : ∀ v : m100_Vec3 F, m100_starPower s v = m100_trianglePower (m100_starToTriangleCloakDual s) v := by
    intro v; rw [m100_star_power_equals_boundary_work s v hGsum_ne, hdtn v, m100_triangle_dtn_power_identity]
  exact ⟨⟨hpos12, hpos23, hpos31⟩, ⟨rfl, rfl, fun h => by cases h⟩, hdtn, hpow⟩

/-! ### Section 100.3: 100% Passive Positive-Resistor Topological Equipotential Invisibility Cage -/
/-- Four-arm positive-resistor Wheatstone invisibility cage (`G₁ : A → P`, `G₂ : P → B`, `G₃ : A → Q`, `G₄ : Q → B`). -/
structure m100_WheatstoneCloakCage (F : Type u) where
  G1 : F
  G2 : F
  G3 : F
  G4 : F
/-- Strictly positive passive resistor cage satisfying exact conjugate ratio balance `G₁ · G₄ = G₂ · G₃`. -/
def m100_IsBalancedPositiveCage (c : m100_WheatstoneCloakCage F) : Prop :=
  (0 : F) < c.G1 ∧ (0 : F) < c.G2 ∧ (0 : F) < c.G3 ∧ (0 : F) < c.G4 ∧ c.G1 * c.G4 = c.G2 * c.G3
/-- Common interior equipotential `v_cage(v_A, v_B) = (G₁ v_A + G₂ v_B) / (G₁ + G₂)` of conjugate nodes `(P, Q)`. -/
def m100_cageNodePotential (c : m100_WheatstoneCloakCage F) (vA vB : F) : F :=
  (c.G1 * vA + c.G2 * vB) / (c.G1 + c.G2)
/-- Subnetwork-independent external terminal conductance `G_AB = G₁ G₂ / (G₁ + G₂) + G₃ G₄ / (G₃ + G₄)`. -/
def m100_cageTerminalConductance (c : m100_WheatstoneCloakCage F) : F :=
  (c.G1 * c.G2) / (c.G1 + c.G2) + (c.G3 * c.G4) / (c.G3 + c.G4)
/-- External port current `I_AB` entering terminal `A` for interior node potentials `(v_P, v_Q)`. -/
def m100_cageTerminalCurrent (c : m100_WheatstoneCloakCage F) (vA vP vQ : F) : F :=
  c.G1 * (vA - vP) + c.G3 * (vA - vQ)
/-- Exact divider balance `G₁ · G₄ = G₂ · G₃ ⟹ (G₁ v_A + G₂ v_B) / (G₁ + G₂) = (G₃ v_A + G₄ v_B) / (G₃ + G₄)`. -/
theorem m100_cage_conjugate_divider_balance (c : m100_WheatstoneCloakCage F) (hc : m100_IsBalancedPositiveCage c) (vA vB : F) :
    (c.G1 * vA + c.G2 * vB) / (c.G1 + c.G2) = (c.G3 * vA + c.G4 * vB) / (c.G3 + c.G4) := by
  have h12 : c.G1 + c.G2 ≠ 0 := ne_of_gt (add_pos hc.1 hc.2.1)
  have h34 : c.G3 + c.G4 ≠ 0 := ne_of_gt (add_pos hc.2.2.1 hc.2.2.2.1)
  have t14 : c.G1 * c.G4 = c.G3 * c.G2 := hc.2.2.2.2.trans (mul_comm c.G2 c.G3)
  have t23 : c.G2 * c.G3 = c.G4 * c.G1 := hc.2.2.2.2.symm.trans (mul_comm c.G1 c.G4)
  apply eq_of_mul_right_cancel h34; apply eq_of_mul_right_cancel h12
  rw [mul_assoc (((c.G1 * vA + c.G2 * vB) / (c.G1 + c.G2))), mul_comm (c.G3 + c.G4) (c.G1 + c.G2), ← mul_assoc (((c.G1 * vA + c.G2 * vB) / (c.G1 + c.G2))), div_mul_cancel _ h12, div_mul_cancel _ h34]
  calc (c.G1 * vA + c.G2 * vB) * (c.G3 + c.G4)
    _ = ((c.G1 * c.G3) * vA + (c.G1 * c.G4) * vA) + ((c.G2 * c.G3) * vB + (c.G2 * c.G4) * vB) := by
        rw [add_mul, mul_add, mul_add,
            mul_assoc c.G1 vA c.G3, mul_comm vA c.G3, ← mul_assoc c.G1 c.G3 vA,
            mul_assoc c.G1 vA c.G4, mul_comm vA c.G4, ← mul_assoc c.G1 c.G4 vA,
            mul_assoc c.G2 vB c.G3, mul_comm vB c.G3, ← mul_assoc c.G2 c.G3 vB,
            mul_assoc c.G2 vB c.G4, mul_comm vB c.G4, ← mul_assoc c.G2 c.G4 vB]
    _ = ((c.G3 * c.G1) * vA + (c.G4 * c.G1) * vB) + ((c.G3 * c.G2) * vA + (c.G4 * c.G2) * vB) := by
        rw [mul_comm c.G1 c.G3, t14, t23, mul_comm c.G2 c.G4]; exact add_add_add_comm _ _ _ _
    _ = (c.G3 * vA + c.G4 * vB) * (c.G1 + c.G2) := by
        rw [mul_add (c.G3 * vA + c.G4 * vB) c.G1 c.G2, add_mul, add_mul,
            mul_assoc c.G3 vA c.G1, mul_comm vA c.G1, ← mul_assoc c.G3 c.G1 vA,
            mul_assoc c.G4 vB c.G1, mul_comm vB c.G1, ← mul_assoc c.G4 c.G1 vB,
            mul_assoc c.G3 vA c.G2, mul_comm vA c.G2, ← mul_assoc c.G3 c.G2 vA,
            mul_assoc c.G4 vB c.G2, mul_comm vB c.G2, ← mul_assoc c.G4 c.G2 vB]
/-- Unique KCL Equipotential Locking: for ANY passive/dissipative nonlinear subnetwork `i_H` (`∀ d, 0 ≤ d * i_H(d)` and `i_H(0) = 0`), EVERY interior KCL solution satisfies `v_P = v_Q = v_cage`! -/
theorem m100_cage_passive_monotone_forced_equipotential (c : m100_WheatstoneCloakCage F) (hc : m100_IsBalancedPositiveCage c)
    (i_H : F → F) (h_zero : i_H 0 = 0) (h_passive : ∀ d : F, (0 : F) ≤ d * i_H d)
    (vA vB vP vQ : F)
    (h_kcl_P : (c.G1 * (vP - vA) + c.G2 * (vP - vB)) + i_H (vP - vQ) = 0)
    (h_kcl_Q : (c.G3 * (vQ - vA) + c.G4 * (vQ - vB)) - i_H (vP - vQ) = 0) :
    vP = vQ ∧ vP = m100_cageNodePotential c vA vB ∧ vQ = m100_cageNodePotential c vA vB := by
  let vc := m100_cageNodePotential c vA vB
  have h12_pos : (0 : F) < c.G1 + c.G2 := add_pos hc.1 hc.2.1
  have h34_pos : (0 : F) < c.G3 + c.G4 := add_pos hc.2.2.1 hc.2.2.2.1
  have h12_ne : c.G1 + c.G2 ≠ 0 := ne_of_gt h12_pos
  have h34_ne : c.G3 + c.G4 ≠ 0 := ne_of_gt h34_pos
  have arm_factor : ∀ (Ga Gb u : F), Ga + Gb ≠ 0 →
      Ga * (u - vA) + Gb * (u - vB) = (Ga + Gb) * (u - (Ga * vA + Gb * vB) / (Ga + Gb)) := by
    intro Ga Gb u hne; rw [mul_sub Ga, mul_sub Gb, sub_add_sub_comm, ← add_mul, mul_sub (Ga + Gb), mul_div_cancel_left _ hne]
  have hP_lin : (c.G1 + c.G2) * (vP - vc) = -(i_H (vP - vQ)) := by
    have h1 := arm_factor c.G1 c.G2 vP h12_ne
    change (c.G1 * (vP - vA) + c.G2 * (vP - vB)) = (c.G1 + c.G2) * (vP - vc) at h1
    rw [h1, add_comm] at h_kcl_P; exact eq_neg_of_add_eq_zero h_kcl_P
  have hQ_lin : (c.G3 + c.G4) * (vQ - vc) = i_H (vP - vQ) := by
    have h2 := arm_factor c.G3 c.G4 vQ h34_ne
    rw [← m100_cage_conjugate_divider_balance c hc vA vB] at h2
    change (c.G3 * (vQ - vA) + c.G4 * (vQ - vB)) = (c.G3 + c.G4) * (vQ - vc) at h2
    rw [h2] at h_kcl_Q; exact sub_eq_zero_iff.mp h_kcl_Q
  have hvP_sub : vP - vc = -(i_H (vP - vQ)) * inv (c.G1 + c.G2) := by
    rw [← div_eq_mul_inv]; exact (eq_div_iff_mul_eq h12_ne).mpr hP_lin
  have hvQ_sub : vQ - vc = i_H (vP - vQ) * inv (c.G3 + c.G4) := by
    rw [← div_eq_mul_inv]; exact (eq_div_iff_mul_eq h34_ne).mpr hQ_lin
  have hdiff_eq : vP - vQ = -((i_H (vP - vQ)) * (inv (c.G1 + c.G2) + inv (c.G3 + c.G4))) := by
    calc vP - vQ
      _ = (vP - vc) - (vQ - vc) := by rw [← sub_add_sub_cancel vP vc vQ, ← neg_sub vQ vc, ← sub_eq_add_neg]
      _ = -((i_H (vP - vQ)) * (inv (c.G1 + c.G2) + inv (c.G3 + c.G4))) := by
          rw [hvP_sub, hvQ_sub, neg_mul, sub_eq_add_neg, ← neg_add, ← mul_add]
  have hd_zero : vP - vQ = 0 := by
    let d := vP - vQ; let K := inv (c.G1 + c.G2) + inv (c.G3 + c.G4)
    have hK_pos : (0 : F) < K := add_pos (inv_pos h12_pos) (inv_pos h34_pos)
    have hdd : d * d = d * (-(i_H d * K)) := congrArg (fun z => d * z) hdiff_eq
    have hsq_eq : sq d + (d * i_H d) * K = 0 := by
      unfold sq; rw [hdd, mul_neg, ← mul_assoc d (i_H d) K, neg_add_cancel]
    have hterm_nn : (0 : F) ≤ (d * i_H d) * K := mul_nonneg (h_passive d) (le_of_lt hK_pos)
    cases OrderedField.lt_trichotomy d 0 with
    | inl hlt =>
      have hne : d ≠ 0 := fun h => OrderedField.lt_irrefl (0 : F) (h ▸ hlt)
      have hpos := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) hterm_nn
      rw [hsq_eq] at hpos; exact False.elim (OrderedField.lt_irrefl 0 hpos)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hpos := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hgt)) hterm_nn
        rw [hsq_eq] at hpos; exact False.elim (OrderedField.lt_irrefl 0 hpos)
  have hvPQ : vP = vQ := sub_eq_zero_iff.mp hd_zero
  have hvP_vc : vP = vc := by
    apply sub_eq_zero_iff.mp; rw [hvP_sub, hd_zero, h_zero, neg_zero, zero_mul]
  exact ⟨hvPQ, hvP_vc, hvPQ.symm.trans hvP_vc⟩
/-- **Flagship Theorem 3 (`invented_m100_passive_positive_resistor_equipotential_cage_arbitrary_subnetwork_cloak`)**: Embed ANY arbitrary passive or nonlinear subnetwork `H` (`i_H(0) = 0`) across conjugate nodes `(P, Q)` of a balanced `4`-arm positive-resistor cage (`G₁ · G₄ = G₂ · G₃`): for ALL `(v_A, v_B) ∈ F²`, `v_P = v_Q` holds identically (`i_H(0) = 0`), and terminal current `I_AB` and conductance `G_AB > 0` are **100% INDEPENDENT of `i_H`**! -/
theorem invented_m100_passive_positive_resistor_equipotential_cage_arbitrary_subnetwork_cloak (c : m100_WheatstoneCloakCage F) (hc : m100_IsBalancedPositiveCage c)
    (i_H1 i_H2 : F → F) (hz1 : i_H1 0 = 0) (hz2 : i_H2 0 = 0) (vA vB : F) :
    let vc := m100_cageNodePotential c vA vB
    (0 : F) < m100_cageTerminalConductance c ∧
    ((c.G1 * (vc - vA) + c.G2 * (vc - vB)) + i_H1 (vc - vc) = 0 ∧
     (c.G3 * (vc - vA) + c.G4 * (vc - vB)) - i_H1 (vc - vc) = 0) ∧
    ((c.G1 * (vc - vA) + c.G2 * (vc - vB)) + i_H2 (vc - vc) = 0 ∧
     (c.G3 * (vc - vA) + c.G4 * (vc - vB)) - i_H2 (vc - vc) = 0) ∧
    (i_H1 (vc - vc) = 0 ∧ i_H2 (vc - vc) = 0) ∧
    m100_cageTerminalCurrent c vA vc vc = m100_cageTerminalConductance c * (vA - vB) ∧
    ((∀ d : F, (0 : F) ≤ d * i_H1 d) →
      ∀ vP vQ : F,
        (c.G1 * (vP - vA) + c.G2 * (vP - vB)) + i_H1 (vP - vQ) = 0 →
        (c.G3 * (vQ - vA) + c.G4 * (vQ - vB)) - i_H1 (vP - vQ) = 0 →
        vP = vQ ∧ m100_cageTerminalCurrent c vA vP vQ = m100_cageTerminalConductance c * (vA - vB)) := by
  dsimp
  let vc := m100_cageNodePotential c vA vB
  have h12_pos : (0 : F) < c.G1 + c.G2 := add_pos hc.1 hc.2.1
  have h34_pos : (0 : F) < c.G3 + c.G4 := add_pos hc.2.2.1 hc.2.2.2.1
  have h12_ne : c.G1 + c.G2 ≠ 0 := ne_of_gt h12_pos
  have h34_ne : c.G3 + c.G4 ≠ 0 := ne_of_gt h34_pos
  have hG_AB_pos : (0 : F) < m100_cageTerminalConductance c :=
    add_pos (div_pos (OrderedField.mul_pos hc.1 hc.2.1) h12_pos)
            (div_pos (OrderedField.mul_pos hc.2.2.1 hc.2.2.2.1) h34_pos)
  have arm_zero : ∀ (Ga Gb : F), Ga + Gb ≠ 0 →
      Ga * (((Ga * vA + Gb * vB) / (Ga + Gb)) - vA) + Gb * (((Ga * vA + Gb * vB) / (Ga + Gb)) - vB) = 0 := by
    intro Ga Gb hne; apply eq_of_mul_right_cancel hne
    rw [zero_mul, add_mul, mul_assoc Ga _ (Ga + Gb), sub_mul _ vA (Ga + Gb), div_mul_cancel _ hne, mul_assoc Gb _ (Ga + Gb), sub_mul _ vB (Ga + Gb), div_mul_cancel _ hne]
    have p1 : (Ga * vA + Gb * vB) - vA * (Ga + Gb) = Gb * (vB - vA) := by
      rw [mul_add vA Ga Gb, mul_comm vA Ga, mul_comm vA Gb, ← sub_add_sub_comm, sub_self, zero_add, ← mul_sub]
    have p2 : (Ga * vA + Gb * vB) - vB * (Ga + Gb) = Ga * (vA - vB) := by
      rw [mul_add vB Ga Gb, mul_comm vB Ga, mul_comm vB Gb, ← sub_add_sub_comm, sub_self, add_zero, ← mul_sub]
    rw [p1, p2, ← neg_sub vA vB, mul_neg Gb (vA - vB), mul_neg Ga (Gb * (vA - vB)), ← mul_assoc Ga Gb, ← mul_assoc Gb Ga, mul_comm Gb Ga, neg_add_cancel]
  have hkcl_upper : c.G1 * (vc - vA) + c.G2 * (vc - vB) = 0 := arm_zero c.G1 c.G2 h12_ne
  have hkcl_lower : c.G3 * (vc - vA) + c.G4 * (vc - vB) = 0 := by
    change c.G3 * (m100_cageNodePotential c vA vB - vA) + c.G4 * (m100_cageNodePotential c vA vB - vB) = 0
    unfold m100_cageNodePotential; rw [m100_cage_conjugate_divider_balance c hc vA vB]
    exact arm_zero c.G3 c.G4 h34_ne
  have arm_curr : ∀ (Ga Gb : F), Ga + Gb ≠ 0 →
      Ga * (vA - (Ga * vA + Gb * vB) / (Ga + Gb)) = ((Ga * Gb) / (Ga + Gb)) * (vA - vB) := by
    intro Ga Gb hne; apply eq_of_mul_right_cancel hne
    rw [mul_assoc Ga, sub_mul, div_mul_cancel _ hne, mul_add vA Ga Gb, mul_comm vA Ga, mul_comm vA Gb,
        ← sub_add_sub_comm, sub_self, zero_add, ← mul_sub, ← mul_assoc Ga Gb,
        mul_assoc ((Ga * Gb) / (Ga + Gb)) (vA - vB) (Ga + Gb), mul_comm (vA - vB) (Ga + Gb),
        ← mul_assoc ((Ga * Gb) / (Ga + Gb)), div_mul_cancel _ hne]
  have hI_AB : m100_cageTerminalCurrent c vA vc vc = m100_cageTerminalConductance c * (vA - vB) := by
    unfold m100_cageTerminalCurrent m100_cageTerminalConductance
    change c.G1 * (vA - m100_cageNodePotential c vA vB) + c.G3 * (vA - m100_cageNodePotential c vA vB) = _
    unfold m100_cageNodePotential
    rw [arm_curr c.G1 c.G2 h12_ne, m100_cage_conjugate_divider_balance c hc vA vB, arm_curr c.G3 c.G4 h34_ne, ← add_mul]
  refine ⟨hG_AB_pos, ?_, ?_, ?_, hI_AB, ?_⟩
  · rw [hkcl_upper, hkcl_lower, sub_self, hz1, add_zero, sub_zero]; exact ⟨rfl, rfl⟩
  · rw [hkcl_upper, hkcl_lower, sub_self, hz2, add_zero, sub_zero]; exact ⟨rfl, rfl⟩
  · rw [sub_self, hz1, hz2]; exact ⟨rfl, rfl⟩
  · intro hpass vP vQ hP hQ
    have hlock := m100_cage_passive_monotone_forced_equipotential c hc i_H1 hz1 hpass vA vB vP vQ hP hQ
    rw [hlock.2.1, hlock.2.2]; exact ⟨rfl, hI_AB⟩

/-! ### Section 100.4: Full Multi-Port Active Non-Foster Calderón Schur Cloak (`All-Angle Electrical Invisibility`) -/
/-- Baseline empty-host `B`-port interior equilibrium potential `v₀ = (∑_b g_b v_b) / (∑_b g_b)`. -/
def m100_hostStarPotential {B : Nat} (g : Fin B → F) (v : Fin B → F) : F :=
  finSum B (fun b => g b * v b) / finSum B g
/-- Baseline empty-host `B × B` Dirichlet-to-Neumann (`DtN`) boundary current map `Λ_host(v)(a)`. -/
def m100_hostStarDtN {B : Nat} (g : Fin B → F) (v : Fin B → F) (a : Fin B) : F :=
  g a * (v a - m100_hostStarPotential g v)
/-- Defective conductive target interior potential `v₀' = (∑_b g'_b v_b) / (G_target + ∑_b g'_b)`. -/
def m100_targetInteriorPotential {B : Nat} (g' : Fin B → F) (G_target : F) (v : Fin B → F) : F :=
  finSum B (fun b => g' b * v b) / (G_target + finSum B g')
/-- Uncloaked defective target `B`-port `DtN` current response `Λ_target(v)(a)`. -/
def m100_targetDtN {B : Nat} (g' : Fin B → F) (G_target : F) (v : Fin B → F) (a : Fin B) : F :=
  g' a * (v a - m100_targetInteriorPotential g' G_target v)
/-- Active Non-Foster (`NIC`) boundary-port compensating ground shunt `G_cloak(a) = - (g'_a · G_target) / G'_sum`. -/
def m100_calderonCloakShunt {B : Nat} (g' : Fin B → F) (G_target : F) (a : Fin B) : F :=
  -((g' a * G_target) / (G_target + finSum B g'))
/-- Closed-form Schur-complement pairwise boundary-ring cloaking conductance `Δg_{ab} = g_a g_b / G_sum - g'_a g'_b / G'_sum`. -/
def m100_calderonCloakRing {B : Nat} (g g' : Fin B → F) (G_target : F) (a b : Fin B) : F :=
  (g a * g b) / finSum B g - (g' a * g' b) / (G_target + finSum B g')
/-- Cloaked target `B`-port `DtN` boundary response `Λ_cloaked(v)(a)`. -/
def m100_cloakedTargetDtN {B : Nat} (g g' : Fin B → F) (G_target : F) (v : Fin B → F) (a : Fin B) : F :=
  (m100_targetDtN g' G_target v a + m100_calderonCloakShunt g' G_target a * v a) +
    finSum B (fun b => m100_calderonCloakRing g g' G_target a b * (v a - v b))
/-- Exact pairwise Schur-complement representation `Λ_host(v)(a) = ∑_b ((g_a g_b) / G_sum) (v_a - v_b)`. -/
theorem m100_host_star_dtn_pairwise_form {B : Nat} (g : Fin B → F) (hG : finSum B g ≠ 0) (v : Fin B → F) (a : Fin B) :
    m100_hostStarDtN g v a = finSum B (fun b => ((g a * g b) / finSum B g) * (v a - v b)) := by
  unfold m100_hostStarDtN m100_hostStarPotential
  apply eq_of_mul_right_cancel hG
  have h_lhs : (g a * (v a - finSum B (fun b => g b * v b) / finSum B g)) * finSum B g =
      finSum B (fun b => (g a * g b) * (v a - v b)) := by
    rw [mul_assoc, sub_mul, div_mul_cancel _ hG, mul_finSum B (v a) g]
    have hc : finSum B (fun b => v a * g b) = finSum B (fun b => g b * v a) :=
      finSum_congr (fun b => mul_comm (v a) (g b))
    rw [hc, ← finSum_sub, mul_finSum]
    exact finSum_congr (fun b => by rw [← mul_sub (g b), ← mul_assoc])
  have h_rhs : (finSum B (fun b => ((g a * g b) / finSum B g) * (v a - v b))) * finSum B g =
      finSum B (fun b => (g a * g b) * (v a - v b)) := by
    rw [m100_finSum_mul]
    exact finSum_congr (fun b => by
      rw [mul_assoc ((g a * g b) / finSum B g) (v a - v b) (finSum B g), mul_comm (v a - v b) (finSum B g),
          ← mul_assoc ((g a * g b) / finSum B g) (finSum B g) (v a - v b), div_mul_cancel _ hG])
  exact h_lhs.trans h_rhs.symm
/-- Exact Schur-complement decomposition of a leaky `B`-port defective target into port leak shunt + pairwise ring. -/
theorem m100_defective_target_dtn_decomposition {B : Nat} (g' : Fin B → F) (G_target : F) (hG' : G_target + finSum B g' ≠ 0) (v : Fin B → F) (a : Fin B) :
    m100_targetDtN g' G_target v a =
      ((g' a * G_target) / (G_target + finSum B g')) * v a +
        finSum B (fun b => ((g' a * g' b) / (G_target + finSum B g')) * (v a - v b)) := by
  unfold m100_targetDtN m100_targetInteriorPotential
  let Gs := G_target + finSum B g'
  apply eq_of_mul_right_cancel hG'
  have h_lhs : (g' a * (v a - finSum B (fun b => g' b * v b) / Gs)) * Gs =
      (g' a * G_target) * v a + finSum B (fun b => (g' a * g' b) * (v a - v b)) := by
    rw [mul_assoc, sub_mul, div_mul_cancel _ hG', mul_add (v a) G_target (finSum B g'),
        sub_eq_add_neg, add_assoc, ← sub_eq_add_neg, mul_add (g' a),
        mul_comm (v a) G_target, ← mul_assoc (g' a) G_target (v a), mul_finSum B (v a) g']
    have hc : finSum B (fun b => v a * g' b) = finSum B (fun b => g' b * v a) :=
      finSum_congr (fun b => mul_comm (v a) (g' b))
    rw [hc, ← finSum_sub, mul_finSum]
    have hsub : finSum B (fun b => g' a * (g' b * v a - g' b * v b)) =
        finSum B (fun b => (g' a * g' b) * (v a - v b)) :=
      finSum_congr (fun b => by rw [← mul_sub (g' b), ← mul_assoc])
    rw [hsub]
  have h_rhs : ((((g' a * G_target) / Gs) * v a) + finSum B (fun b => ((g' a * g' b) / Gs) * (v a - v b))) * Gs =
      (g' a * G_target) * v a + finSum B (fun b => (g' a * g' b) * (v a - v b)) := by
    rw [add_mul, mul_assoc ((g' a * G_target) / Gs) (v a) Gs, mul_comm (v a) Gs, ← mul_assoc ((g' a * G_target) / Gs) Gs (v a), div_mul_cancel _ hG', m100_finSum_mul]
    have hsum : finSum B (fun b => (((g' a * g' b) / Gs) * (v a - v b)) * Gs) =
        finSum B (fun b => (g' a * g' b) * (v a - v b)) :=
      finSum_congr (fun b => by
        rw [mul_assoc ((g' a * g' b) / Gs) (v a - v b) Gs, mul_comm (v a - v b) Gs,
            ← mul_assoc ((g' a * g' b) / Gs) Gs (v a - v b), div_mul_cancel _ hG'])
    rw [hsum]
  exact h_lhs.trans h_rhs.symm
/-- **Flagship Theorem 4 (`invented_m100_multiport_active_nonfoster_schur_cloak_exact_zero_scattering`)**: Surrounding ANY `B`-port leaky defective target `(g'_b, G_target)` solely on the boundary ports by active shunt `G_cloak(a)` and closed-form Schur ring `Δg_{ab} = g_a g_b / G_sum - g'_a g'_b / G'_sum` restores `Λ_cloaked v = Λ_host v` IDENTICALLY for ALL `v : Fin B → F` (`100%` all-angle invisibility)! -/
theorem invented_m100_multiport_active_nonfoster_schur_cloak_exact_zero_scattering {B : Nat} (g g' : Fin B → F) (G_target : F)
    (hG : finSum B g ≠ 0) (hG' : G_target + finSum B g' ≠ 0) :
    (∀ (v : Fin B → F) (a : Fin B), m100_cloakedTargetDtN g g' G_target v a = m100_hostStarDtN g v a) ∧
    (∀ v : Fin B → F, dot v (m100_cloakedTargetDtN g g' G_target v) = dot v (m100_hostStarDtN g v)) ∧
    (∀ a : Fin B, (0 : F) < g' a → (0 : F) < G_target → (0 : F) < G_target + finSum B g' →
      m100_calderonCloakShunt g' G_target a < 0) := by
  have hdtn : ∀ (v : Fin B → F) (a : Fin B),
      m100_cloakedTargetDtN g g' G_target v a = m100_hostStarDtN g v a := by
    intro v a; unfold m100_cloakedTargetDtN m100_calderonCloakShunt m100_calderonCloakRing
    rw [m100_defective_target_dtn_decomposition g' G_target hG' v a, m100_host_star_dtn_pairwise_form g hG v a]
    let s := ((g' a * G_target) / (G_target + finSum B g')) * v a
    let r' := finSum B (fun b => ((g' a * g' b) / (G_target + finSum B g')) * (v a - v b))
    have hneg_s : (-((g' a * G_target) / (G_target + finSum B g'))) * v a = -s := neg_mul _ (v a)
    change ((s + r') + (-((g' a * G_target) / (G_target + finSum B g'))) * v a) +
      finSum B (fun b => ((g a * g b) / finSum B g - (g' a * g' b) / (G_target + finSum B g')) * (v a - v b)) = _
    rw [hneg_s, add_comm s r', add_assoc r' s (-s), add_neg_cancel s, add_zero, ← finSum_add]
    exact finSum_congr (fun b => by rw [← add_mul, add_comm ((g' a * g' b) / (G_target + finSum B g')), sub_add_cancel])
  have hpow : ∀ v : Fin B → F, dot v (m100_cloakedTargetDtN g g' G_target v) = dot v (m100_hostStarDtN g v) :=
    fun v => finSum_congr (fun a => by rw [hdtn v a])
  have hnic : ∀ a : Fin B, (0 : F) < g' a → (0 : F) < G_target → (0 : F) < G_target + finSum B g' →
      m100_calderonCloakShunt g' G_target a < 0 := by
    intro a hga hGt hGs; unfold m100_calderonCloakShunt
    have hlt := OrderedField.add_lt_add_left (div_pos (OrderedField.mul_pos hga hGt) hGs)
      (-((g' a * G_target) / (G_target + finSum B g')))
    rw [add_zero, neg_add_cancel] at hlt; exact hlt
  exact ⟨hdtn, hpow, hnic⟩

/-! ### Section 100.5: General Partitioned-Laplacian Schur-Complement DtN Properties & Two-Step Kron Associativity -/
/-- Finite-dimensional matrix-vector product `(M x)_r = ∑_{c < C} M_{r,c} x_c`. -/
def m100_matVec {R C : Nat} (M : Fin R → Fin C → F) (x : Fin C → F) (r : Fin R) : F :=
  finSum C (fun c => M r c * x c)
/-- Matrix transpose `(M^T)_{c,r} = M_{r,c}`. -/
def m100_transpose {R C : Nat} (M : Fin R → Fin C → F) (c : Fin C) (r : Fin R) : F := M r c
/-- Matrix-matrix product `(A B)_{r,c} = ∑_{m < M} A_{r,m} B_{m,c}`. -/
def m100_matMul {R M C : Nat} (A : Fin R → Fin M → F) (B : Fin M → Fin C → F) (r : Fin R) (c : Fin C) : F :=
  finSum M (fun m => A r m * B m c)
/-- Finite-dimensional Kronecker identity matrix `I_{i,j} = (if i = j then 1 else 0)`. -/
def m100_eye (n : Nat) (i j : Fin n) : F := if i = j then 1 else 0
/-- Adjoint identity for finite-dimensional matrix-vector products: `⟨u, M v⟩ = ⟨M^T u, v⟩`. -/
theorem m100_dot_matVec_transpose {R C : Nat} (M : Fin R → Fin C → F) (u : Fin R → F) (v : Fin C → F) :
    dot u (m100_matVec M v) = dot (m100_matVec (m100_transpose M) u) v := by
  unfold dot m100_matVec m100_transpose
  have h1 : finSum R (fun r => u r * finSum C (fun c => M r c * v c)) =
      finSum R (fun r => finSum C (fun c => u r * (M r c * v c))) :=
    finSum_congr (fun r => mul_finSum C (u r) _)
  rw [h1, finSum_comm R C]
  exact finSum_congr (fun c => by
    rw [m100_finSum_mul R (fun r => M r c * u r) (v c)]
    exact finSum_congr (fun r => by rw [← mul_assoc (u r) (M r c) (v c), mul_comm (u r) (M r c)]))
/-- Associativity of finite-dimensional matrix multiplication `((A B) C) = (A (B C))`. -/
theorem m100_matMul_assoc {N1 N2 N3 N4 : Nat} (A : Fin N1 → Fin N2 → F) (B : Fin N2 → Fin N3 → F) (C : Fin N3 → Fin N4 → F) (i : Fin N1) (l : Fin N4) :
    m100_matMul (m100_matMul A B) C i l = m100_matMul A (m100_matMul B C) i l := by
  unfold m100_matMul
  have h1 : finSum N3 (fun k => finSum N2 (fun j => A i j * B j k) * C k l) =
      finSum N3 (fun k => finSum N2 (fun j => (A i j * B j k) * C k l)) :=
    finSum_congr (fun k => m100_finSum_mul N2 _ (C k l))
  rw [h1, finSum_comm N3 N2]
  exact finSum_congr (fun j => by
    rw [mul_finSum N3 (A i j)]
    exact finSum_congr (fun k => mul_assoc _ _ _))
/-- Compatibility of matrix multiplication with matrix-vector application `((A B) x) = A (B x)`. -/
theorem m100_matVec_matMul {N1 N2 N3 : Nat} (A : Fin N1 → Fin N2 → F) (B : Fin N2 → Fin N3 → F) (x : Fin N3 → F) (r : Fin N1) :
    m100_matVec (m100_matMul A B) x r = m100_matVec A (m100_matVec B x) r := by
  unfold m100_matVec m100_matMul
  have h1 : finSum N3 (fun c => finSum N2 (fun m => A r m * B m c) * x c) =
      finSum N3 (fun c => finSum N2 (fun m => (A r m * B m c) * x c)) :=
    finSum_congr (fun c => m100_finSum_mul N2 _ (x c))
  rw [h1, finSum_comm N3 N2]
  exact finSum_congr (fun m => by
    rw [mul_finSum N3 (A r m)]
    exact finSum_congr (fun c => mul_assoc _ _ _))
/-- Left, right, and vector identity laws for the Kronecker matrix `m100_eye`. -/
theorem m100_matMul_eye {R C : Nat} (M : Fin R → Fin C → F) (x : Fin R → F) : (∀ (r : Fin R) (c : Fin C), m100_matMul (m100_eye R) M r c = M r c) ∧
    (∀ (r : Fin R) (c : Fin C), m100_matMul M (m100_eye C) r c = M r c) ∧
    (∀ r : Fin R, m100_matVec (m100_eye R) x r = x r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r c; unfold m100_matMul m100_eye
    have hc : finSum R (fun m => (if r = m then (1 : F) else 0) * M m c) = finSum R (fun m => if r = m then M m c else 0) :=
      finSum_congr (fun m => by
        cases (inferInstance : Decidable (r = m)) with
        | isTrue h => rw [if_pos h, if_pos h, one_mul]
        | isFalse h => rw [if_neg h, if_neg h, zero_mul])
    rw [hc, finSum_ite_eq]
  · intro r c; unfold m100_matMul m100_eye
    have hc : finSum C (fun m => M r m * (if m = c then (1 : F) else 0)) = finSum C (fun m => if c = m then M r m else 0) :=
      finSum_congr (fun m => by
        cases (inferInstance : Decidable (c = m)) with
        | isTrue h => rw [if_pos h.symm, if_pos h, mul_one]
        | isFalse h => rw [if_neg (fun h' => h h'.symm), if_neg h, mul_zero])
    rw [hc, finSum_ite_eq]
  · intro r; unfold m100_matVec m100_eye
    have hc : finSum R (fun m => (if r = m then (1 : F) else 0) * x m) = finSum R (fun m => if r = m then x m else 0) :=
      finSum_congr (fun m => by
        cases (inferInstance : Decidable (r = m)) with
        | isTrue h => rw [if_pos h, if_pos h, one_mul]
        | isFalse h => rw [if_neg h, if_neg h, zero_mul])
    rw [hc, finSum_ite_eq]
/-- Partitioned `(B, I)` boundary-interior Laplacian system with interior Green's inverse `G_II = L_II⁻¹`. -/
structure m100_PartitionedLaplacian (F : Type u) (B I : Nat) where
  L_BB : Fin B → Fin B → F
  L_BI : Fin B → Fin I → F
  L_II : Fin I → Fin I → F
  G_II : Fin I → Fin I → F
/-- Well-posedness axioms for a symmetric zero-row-sum partitioned Laplacian with invertible interior `L_II`. -/
structure m100_ValidPartitionedLaplacian {B I : Nat} (P : m100_PartitionedLaplacian F B I) : Prop where
  sym_BB       : ∀ a b : Fin B, P.L_BB a b = P.L_BB b a
  sym_II       : ∀ i j : Fin I, P.L_II i j = P.L_II j i
  left_inv_II  : ∀ i j : Fin I, m100_matMul P.G_II P.L_II i j = m100_eye I i j
  right_inv_II : ∀ i j : Fin I, m100_matMul P.L_II P.G_II i j = m100_eye I i j
  null_B       : ∀ b : Fin B, finSum B (fun b' => P.L_BB b b') + finSum I (fun i => P.L_BI b i) = 0
  null_I       : ∀ i : Fin I, finSum B (fun b => P.L_BI b i) + finSum I (fun j => P.L_II i j) = 0
/-- Harmonic interior equilibrium extension `v_I^*(v_B) = - G_II (L_BI^T v_B)`. -/
def m100_harmonicInterior {B I : Nat} (P : m100_PartitionedLaplacian F B I) (v_B : Fin B → F) (i : Fin I) : F :=
  -(m100_matVec P.G_II (m100_matVec (m100_transpose P.L_BI) v_B) i)
/-- Schur-complement Dirichlet-to-Neumann (`DtN`) matrix `Λ = L_BB - L_BI G_II L_BI^T`. -/
def m100_schurDtNMatrix {B I : Nat} (P : m100_PartitionedLaplacian F B I) (a b : Fin B) : F :=
  P.L_BB a b - m100_matMul P.L_BI (m100_matMul P.G_II (m100_transpose P.L_BI)) a b
/-- Schur-complement boundary `DtN` operator `Λ(v_B)`. -/
def m100_schurDtNOp {B I : Nat} (P : m100_PartitionedLaplacian F B I) (v_B : Fin B → F) : Fin B → F :=
  m100_matVec (m100_schurDtNMatrix P) v_B
/-- Full partitioned quadratic Dirichlet energy `v_B^T L_BB v_B + 2 v_B^T L_BI v_I + v_I^T L_II v_I`. -/
def m100_fullDirichletEnergy {B I : Nat} (P : m100_PartitionedLaplacian F B I) (v_B : Fin B → F) (v_I : Fin I → F) : F :=
  (dot v_B (m100_matVec P.L_BB v_B) + 2 * dot v_B (m100_matVec P.L_BI v_I)) + dot v_I (m100_matVec P.L_II v_I)
/-- Symmetry of the interior Green's operator `G_II` derived automatically from `L_II = L_II^T` and `G_II = L_II⁻¹`. -/
theorem m100_greens_interior_symmetric {B I : Nat} (P : m100_PartitionedLaplacian F B I) (hP : m100_ValidPartitionedLaplacian P) (i j : Fin I) :
    P.G_II i j = P.G_II j i := by
  have heye_G := m100_matMul_eye P.G_II (fun _ => (0 : F))
  have heye_Gt := m100_matMul_eye (m100_transpose P.G_II) (fun _ => (0 : F))
  calc P.G_II i j
    _ = m100_matMul (m100_transpose P.G_II) (m100_eye I) j i := (heye_Gt.2.1 j i).symm
    _ = m100_matMul (m100_transpose P.G_II) (m100_matMul P.L_II P.G_II) j i :=
        finSum_congr (fun m => congrArg (fun z => m100_transpose P.G_II j m * z) (hP.right_inv_II m i).symm)
    _ = m100_matMul (m100_matMul (m100_transpose P.G_II) P.L_II) P.G_II j i :=
        (m100_matMul_assoc (m100_transpose P.G_II) P.L_II P.G_II j i).symm
    _ = m100_matMul (m100_eye I) P.G_II j i := by
        apply finSum_congr; intro m
        have htr : m100_matMul (m100_transpose P.G_II) P.L_II j m = m100_eye I j m := by
          calc finSum I (fun k => P.G_II k j * P.L_II k m)
            _ = finSum I (fun k => P.L_II m k * P.G_II k j) := finSum_congr (fun k => by rw [hP.sym_II k m, mul_comm])
            _ = m100_eye I m j := hP.right_inv_II m j
            _ = m100_eye I j m := by
                unfold m100_eye
                cases (inferInstance : Decidable (m = j)) with
                | isTrue h => rw [if_pos h, if_pos h.symm]
                | isFalse h => rw [if_neg h, if_neg (fun h' => h h'.symm)]
        exact congrArg (fun z => z * P.G_II m i) htr
    _ = P.G_II j i := heye_G.1 j i
/-- Discrete Equipotential Harmonic Extension: constant boundary potential `c · 1` extends to constant `c · 1` in `I`! -/
theorem m100_harmonic_interior_constant_extension {B I : Nat} (P : m100_PartitionedLaplacian F B I) (hP : m100_ValidPartitionedLaplacian P) (c : F) (i : Fin I) :
    m100_harmonicInterior P (fun _ => c) i = c := by
  unfold m100_harmonicInterior
  have h_lbi : ∀ k : Fin I,
      m100_matVec (m100_transpose P.L_BI) (fun _ => c) k = -(m100_matVec P.L_II (fun _ => c) k) := by
    intro k; unfold m100_matVec m100_transpose
    rw [← m100_finSum_mul B (fun b => P.L_BI b k) c, ← m100_finSum_mul I (fun j => P.L_II k j) c]
    have hn := hP.null_I k; rw [add_comm] at hn; rw [eq_neg_of_add_eq_zero hn, neg_mul]
  have h1 : m100_matVec P.G_II (m100_matVec (m100_transpose P.L_BI) (fun _ => c)) i =
      -(m100_matVec (m100_matMul P.G_II P.L_II) (fun _ => c) i) := by
    rw [m100_matVec_matMul P.G_II P.L_II]
    show finSum I (fun k => P.G_II i k * m100_matVec (m100_transpose P.L_BI) (fun _ => c) k) =
      -(finSum I (fun k => P.G_II i k * m100_matVec P.L_II (fun _ => c) k))
    rw [← finSum_neg]; exact finSum_congr (fun k => by rw [h_lbi k, mul_neg])
  rw [h1, neg_neg]
  have h2 : m100_matVec (m100_matMul P.G_II P.L_II) (fun _ => c) i = m100_matVec (m100_eye I) (fun _ => c) i :=
    finSum_congr (fun j => congrArg (fun z => z * c) (hP.left_inv_II i j))
  rw [h2, (m100_matMul_eye P.G_II (fun _ => c)).2.2 i]
/-- **Flagship Theorem 5 (`invented_m100_dtn_schur_complement_conservation_of_nullspace_and_symmetry`)**: For ANY valid partitioned symmetric Laplacian `[[L_BB, L_BI], [L_BI^T, L_II]]`, the boundary DtN map `Λ` is symmetric (`⟨u, Λ v⟩ = ⟨Λ u, v⟩`), annihilates constant potentials (`Λ(c · 1) = 0`), and equals exact interior-equilibrated Dirichlet energy (`⟨v_B, Λ v_B⟩ = m100_fullDirichletEnergy P v_B (v_I^*(v_B))`)! -/
theorem invented_m100_dtn_schur_complement_conservation_of_nullspace_and_symmetry {B I : Nat} (P : m100_PartitionedLaplacian F B I) (hP : m100_ValidPartitionedLaplacian P) :
    (∀ a b : Fin B, m100_schurDtNMatrix P a b = m100_schurDtNMatrix P b a) ∧
    (∀ u v : Fin B → F, dot u (m100_schurDtNOp P v) = dot (m100_schurDtNOp P u) v) ∧
    (∀ (c : F) (b : Fin B), m100_schurDtNOp P (fun _ => c) b = 0) ∧
    (∀ v_B : Fin B → F,
      dot v_B (m100_schurDtNOp P v_B) = m100_fullDirichletEnergy P v_B (m100_harmonicInterior P v_B)) := by
  have dtn_decomp : ∀ (v_B : Fin B → F) (b : Fin B),
      m100_schurDtNOp P v_B b = m100_matVec P.L_BB v_B b + m100_matVec P.L_BI (m100_harmonicInterior P v_B) b := by
    intro v_B b
    have hsub : m100_schurDtNOp P v_B b =
        m100_matVec P.L_BB v_B b - m100_matVec (m100_matMul P.L_BI (m100_matMul P.G_II (m100_transpose P.L_BI))) v_B b := by
      show finSum B (fun c => (P.L_BB b c - m100_matMul P.L_BI (m100_matMul P.G_II (m100_transpose P.L_BI)) b c) * v_B c) =
        finSum B (fun c => P.L_BB b c * v_B c) -
          finSum B (fun c => m100_matMul P.L_BI (m100_matMul P.G_II (m100_transpose P.L_BI)) b c * v_B c)
      rw [← finSum_sub]; exact finSum_congr (fun c => sub_mul _ _ _)
    rw [hsub, m100_matVec_matMul P.L_BI, sub_eq_add_neg]
    apply congrArg (fun z => m100_matVec P.L_BB v_B b + z)
    show -(finSum I (fun i => P.L_BI b i * m100_matVec (m100_matMul P.G_II (m100_transpose P.L_BI)) v_B i)) =
      finSum I (fun i => P.L_BI b i * m100_harmonicInterior P v_B i)
    rw [← finSum_neg]
    exact finSum_congr (fun i => by
      rw [m100_matVec_matMul P.G_II (m100_transpose P.L_BI) v_B i]; exact (mul_neg (P.L_BI b i) _).symm)
  have hsym_mat : ∀ a b : Fin B, m100_schurDtNMatrix P a b = m100_schurDtNMatrix P b a := by
    intro a b; unfold m100_schurDtNMatrix m100_matMul m100_transpose; rw [hP.sym_BB a b]
    apply congrArg (fun z => P.L_BB b a - z)
    have h1 : finSum I (fun i => P.L_BI a i * finSum I (fun j => P.G_II i j * P.L_BI b j)) =
        finSum I (fun i => finSum I (fun j => P.L_BI a i * (P.G_II i j * P.L_BI b j))) :=
      finSum_congr (fun i => mul_finSum I (P.L_BI a i) _)
    rw [h1, finSum_comm I I]
    exact finSum_congr (fun j => by
      rw [mul_finSum I (P.L_BI b j)]
      exact finSum_congr (fun i => by
        rw [m100_greens_interior_symmetric P hP i j, ← mul_assoc (P.L_BI a i) (P.G_II j i) (P.L_BI b j),
            mul_comm (P.L_BI a i * P.G_II j i) (P.L_BI b j), mul_comm (P.L_BI a i) (P.G_II j i)]))
  have hsym_op : ∀ u v : Fin B → F, dot u (m100_schurDtNOp P v) = dot (m100_schurDtNOp P u) v := by
    intro u v; unfold m100_schurDtNOp; rw [m100_dot_matVec_transpose]
    exact finSum_congr (fun b => congrArg (fun z => z * v b)
      (finSum_congr (fun a => congrArg (fun w => w * u a) (hsym_mat a b))))
  have hnull_const : ∀ (c : F) (b : Fin B), m100_schurDtNOp P (fun _ => c) b = 0 := by
    intro c b; rw [dtn_decomp (fun _ => c) b]
    have hext : m100_matVec P.L_BI (m100_harmonicInterior P (fun _ => c)) b = m100_matVec P.L_BI (fun _ => c) b :=
      finSum_congr (fun i => congrArg (fun z => P.L_BI b i * z) (m100_harmonic_interior_constant_extension P hP c i))
    rw [hext]; unfold m100_matVec
    rw [← m100_finSum_mul B (fun b' => P.L_BB b b') c, ← m100_finSum_mul I (fun i => P.L_BI b i) c, ← add_mul, hP.null_B b, zero_mul]
  have henergy : ∀ v_B : Fin B → F,
      dot v_B (m100_schurDtNOp P v_B) = m100_fullDirichletEnergy P v_B (m100_harmonicInterior P v_B) := by
    intro v_B
    let v_I := m100_harmonicInterior P v_B
    let w := m100_matVec (m100_transpose P.L_BI) v_B
    have hint_kcl : ∀ i : Fin I, w i + m100_matVec P.L_II v_I i = 0 := by
      intro i
      have hneg_mv : m100_matVec P.L_II v_I i = -(m100_matVec (m100_matMul P.L_II P.G_II) w i) := by
        rw [m100_matVec_matMul P.L_II P.G_II w i]
        show finSum I (fun k => P.L_II i k * (-(m100_matVec P.G_II w k))) = -(finSum I (fun k => P.L_II i k * m100_matVec P.G_II w k))
        rw [← finSum_neg]; exact finSum_congr (fun k => mul_neg _ _)
      have hc : m100_matVec (m100_matMul P.L_II P.G_II) w i = m100_matVec (m100_eye I) w i :=
        finSum_congr (fun j => congrArg (fun z => z * w j) (hP.right_inv_II i j))
      rw [hneg_mv, hc, (m100_matMul_eye P.G_II w).2.2 i, add_neg_cancel]
    have horth : dot v_B (m100_matVec P.L_BI v_I) + dot v_I (m100_matVec P.L_II v_I) = 0 := by
      rw [m100_dot_matVec_transpose P.L_BI v_B v_I, m100_dot_comm w v_I, ← m100_dot_add_right]
      exact dot_zero_right v_I _ hint_kcl
    unfold m100_fullDirichletEnergy
    have h2 : (2 : F) * dot v_B (m100_matVec P.L_BI v_I) =
        dot v_B (m100_matVec P.L_BI v_I) + dot v_B (m100_matVec P.L_BI v_I) := by
      show ((1 : F) + 1) * dot v_B (m100_matVec P.L_BI v_I) = _; rw [add_mul, one_mul]
    change dot v_B (m100_schurDtNOp P v_B) =
      (dot v_B (m100_matVec P.L_BB v_B) + 2 * dot v_B (m100_matVec P.L_BI v_I)) + dot v_I (m100_matVec P.L_II v_I)
    rw [h2, add_assoc (dot v_B (m100_matVec P.L_BB v_B)), add_assoc (dot v_B (m100_matVec P.L_BI v_I)), horth, add_zero, ← m100_dot_add_right]
    exact finSum_congr (fun b => congrArg (fun z => v_B b * z) (dtn_decomp v_B b))
  exact ⟨hsym_mat, hsym_op, hnull_const, henergy⟩
/-- Three-cluster `(B, I₁, I₂)` partitioned network system for two-step chained Kron-Schur elimination. -/
structure m100_ThreeBlockKronSystem (F : Type u) (B I1 I2 : Nat) where
  L_BB  : Fin B → Fin B → F
  L_B1  : Fin B → Fin I1 → F
  L_B2  : Fin B → Fin I2 → F
  L_1B  : Fin I1 → Fin B → F
  L_11  : Fin I1 → Fin I1 → F
  L_12  : Fin I1 → Fin I2 → F
  L_2B  : Fin I2 → Fin B → F
  L_21  : Fin I2 → Fin I1 → F
  L_22  : Fin I2 → Fin I2 → F
  G_11  : Fin I1 → Fin I1 → F
  G_S22 : Fin I2 → Fin I2 → F
/-- Reduced `I₂` Schur block `S₂₂ = L₂₂ - (L₂₁ G₁₁) L₁₂` obtained after eliminating interior cluster `I₁`. -/
def m100_kronSchur22 {B I1 I2 : Nat} (S : m100_ThreeBlockKronSystem F B I1 I2) (i j : Fin I2) : F :=
  S.L_22 i j - m100_matMul (m100_matMul S.L_21 S.G_11) S.L_12 i j
/-- Sequential two-step Schur-Kron `DtN` matrix eliminating cluster `I₁` first, then cluster `I₂`. -/
def m100_sequentialKronDtN {B I1 I2 : Nat} (S : m100_ThreeBlockKronSystem F B I1 I2) (a b : Fin B) : F :=
  let L_BB_1 := fun x y => S.L_BB x y - m100_matMul (m100_matMul S.L_B1 S.G_11) S.L_1B x y
  let L_B2_1 := fun x j => S.L_B2 x j - m100_matMul (m100_matMul S.L_B1 S.G_11) S.L_12 x j
  let L_2B_1 := fun i y => S.L_2B i y - m100_matMul (m100_matMul S.L_21 S.G_11) S.L_1B i y
  L_BB_1 a b - m100_matMul L_B2_1 (m100_matMul S.G_S22 L_2B_1) a b
/-- Banachiewicz joint `(1,1)` Green's inverse block `G₁₁ + (G₁₁ L₁₂) G_{S22} (L₂₁ G₁₁)`. -/
def m100_jointGreen11 {B I1 I2 : Nat} (S : m100_ThreeBlockKronSystem F B I1 I2) (i j : Fin I1) : F :=
  S.G_11 i j + m100_matMul (m100_matMul S.G_11 S.L_12) (m100_matMul S.G_S22 (m100_matMul S.L_21 S.G_11)) i j
/-- Banachiewicz joint `(1,2)` Green's inverse block `- (G₁₁ L₁₂) G_{S22}`. -/
def m100_jointGreen12 {B I1 I2 : Nat} (S : m100_ThreeBlockKronSystem F B I1 I2) (i : Fin I1) (j : Fin I2) : F :=
  -(m100_matMul (m100_matMul S.G_11 S.L_12) S.G_S22 i j)
/-- Banachiewicz joint `(2,1)` Green's inverse block `- G_{S22} (L₂₁ G₁₁)`. -/
def m100_jointGreen21 {B I1 I2 : Nat} (S : m100_ThreeBlockKronSystem F B I1 I2) (i : Fin I2) (j : Fin I1) : F :=
  -(m100_matMul S.G_S22 (m100_matMul S.L_21 S.G_11) i j)
/-- Simultaneous one-shot Schur-complement `DtN` matrix eliminating `(I₁ ∪ I₂)` jointly via `G_joint`. -/
def m100_simultaneousKronDtN {B I1 I2 : Nat} (S : m100_ThreeBlockKronSystem F B I1 I2) (a b : Fin B) : F :=
  S.L_BB a b -
    ((m100_matMul S.L_B1 (m100_matMul (m100_jointGreen11 S) S.L_1B) a b +
      m100_matMul S.L_B1 (m100_matMul (m100_jointGreen12 S) S.L_2B) a b) +
     (m100_matMul S.L_B2 (m100_matMul (m100_jointGreen21 S) S.L_1B) a b +
      m100_matMul S.L_B2 (m100_matMul S.G_S22 S.L_2B) a b))
/-- Exact `2 × 2` block Banachiewicz inversion identity for `[[L_11, L_12], [L_21, L_22]]`. -/
theorem m100_banachiewicz_joint_interior_inverse {B I1 I2 : Nat} (S : m100_ThreeBlockKronSystem F B I1 I2)
    (h11 : ∀ i j : Fin I1, m100_matMul S.L_11 S.G_11 i j = m100_eye I1 i j)
    (h22 : ∀ i j : Fin I2, m100_matMul (m100_kronSchur22 S) S.G_S22 i j = m100_eye I2 i j) :
    (∀ i j : Fin I1, m100_matMul S.L_11 (m100_jointGreen11 S) i j + m100_matMul S.L_12 (m100_jointGreen21 S) i j = m100_eye I1 i j) ∧
    (∀ (i : Fin I1) (j : Fin I2), m100_matMul S.L_11 (m100_jointGreen12 S) i j + m100_matMul S.L_12 S.G_S22 i j = 0) ∧
    (∀ (i : Fin I2) (j : Fin I1), m100_matMul S.L_21 (m100_jointGreen11 S) i j + m100_matMul S.L_22 (m100_jointGreen21 S) i j = 0) ∧
    (∀ i j : Fin I2, m100_matMul S.L_21 (m100_jointGreen12 S) i j + m100_matMul S.L_22 S.G_S22 i j = m100_eye I2 i j) := by
  have mm_add_r : ∀ {R M C : Nat} (A : Fin R → Fin M → F) (X Y : Fin M → Fin C → F) r c,
      m100_matMul A (fun m col => X m col + Y m col) r c = m100_matMul A X r c + m100_matMul A Y r c := by
    intro R M C A X Y r c; unfold m100_matMul; rw [← finSum_add]; exact finSum_congr (fun _ => mul_add _ _ _)
  have mm_sub_l : ∀ {R M C : Nat} (X Y : Fin R → Fin M → F) (A : Fin M → Fin C → F) r c,
      m100_matMul (fun row m => X row m - Y row m) A r c = m100_matMul X A r c - m100_matMul Y A r c := by
    intro R M C X Y A r c; unfold m100_matMul; rw [← finSum_sub]; exact finSum_congr (fun _ => sub_mul _ _ _)
  have mm_neg_r : ∀ {R M C : Nat} (A : Fin R → Fin M → F) (X : Fin M → Fin C → F) r c,
      m100_matMul A (fun m col => -(X m col)) r c = -(m100_matMul A X r c) := by
    intro R M C A X r c; unfold m100_matMul; rw [← finSum_neg]; exact finSum_congr (fun _ => mul_neg _ _)
  let W := m100_matMul S.G_S22 (m100_matMul S.L_21 S.G_11)
  have hL11_A12 : ∀ (m : Fin I1) (k : Fin I2), m100_matMul S.L_11 (m100_matMul S.G_11 S.L_12) m k = S.L_12 m k := by
    intro m k; rw [← m100_matMul_assoc S.L_11 S.G_11 S.L_12 m k]
    calc finSum I1 (fun p => m100_matMul S.L_11 S.G_11 m p * S.L_12 p k)
      _ = m100_matMul (m100_eye I1) S.L_12 m k := finSum_congr (fun p => by rw [h11 m p])
      _ = S.L_12 m k := (m100_matMul_eye S.L_12 (fun _ => (0 : F))).1 m k
  have hL21_A12 : ∀ (m : Fin I2) (k : Fin I2),
      m100_matMul S.L_21 (m100_matMul S.G_11 S.L_12) m k = m100_matMul (m100_matMul S.L_21 S.G_11) S.L_12 m k :=
    fun m k => (m100_matMul_assoc S.L_21 S.G_11 S.L_12 m k).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; unfold m100_jointGreen11 m100_jointGreen21
    rw [mm_add_r, mm_neg_r, h11 i j, ← m100_matMul_assoc S.L_11 (m100_matMul S.G_11 S.L_12) W]
    have h1 : m100_matMul (m100_matMul S.L_11 (m100_matMul S.G_11 S.L_12)) W i j = m100_matMul S.L_12 W i j :=
      finSum_congr (fun k => congrArg (fun z => z * W k j) (hL11_A12 i k))
    rw [h1, add_assoc, add_neg_cancel, add_zero]
  · intro i j; unfold m100_jointGreen12
    rw [mm_neg_r, ← m100_matMul_assoc S.L_11 (m100_matMul S.G_11 S.L_12) S.G_S22]
    have h2 : m100_matMul (m100_matMul S.L_11 (m100_matMul S.G_11 S.L_12)) S.G_S22 i j = m100_matMul S.L_12 S.G_S22 i j :=
      finSum_congr (fun k => congrArg (fun z => z * S.G_S22 k j) (hL11_A12 i k))
    rw [h2, neg_add_cancel]
  · intro i j; unfold m100_jointGreen11 m100_jointGreen21
    rw [mm_add_r, mm_neg_r, ← m100_matMul_assoc S.L_21 (m100_matMul S.G_11 S.L_12) W]
    have h3 : m100_matMul (m100_matMul S.L_21 (m100_matMul S.G_11 S.L_12)) W i j =
        m100_matMul (m100_matMul (m100_matMul S.L_21 S.G_11) S.L_12) W i j :=
      finSum_congr (fun k => congrArg (fun z => z * W k j) (hL21_A12 i k))
    have hdiff : m100_matMul S.L_22 W i j - m100_matMul (m100_matMul (m100_matMul S.L_21 S.G_11) S.L_12) W i j =
        m100_matMul S.L_21 S.G_11 i j := by
      rw [← mm_sub_l]
      change m100_matMul (m100_kronSchur22 S) (m100_matMul S.G_S22 (m100_matMul S.L_21 S.G_11)) i j = _
      rw [← m100_matMul_assoc (m100_kronSchur22 S) S.G_S22 (m100_matMul S.L_21 S.G_11)]
      calc finSum I2 (fun k => m100_matMul (m100_kronSchur22 S) S.G_S22 i k * m100_matMul S.L_21 S.G_11 k j)
        _ = m100_matMul (m100_eye I2) (m100_matMul S.L_21 S.G_11) i j := finSum_congr (fun k => by rw [h22 i k])
        _ = m100_matMul S.L_21 S.G_11 i j := (m100_matMul_eye (m100_matMul S.L_21 S.G_11) (fun _ => (0 : F))).1 i j
    rw [h3, add_assoc]
    have htail : m100_matMul (m100_matMul (m100_matMul S.L_21 S.G_11) S.L_12) W i j + -(m100_matMul S.L_22 W i j) =
        -(m100_matMul S.L_21 S.G_11 i j) := by
      rw [← hdiff, sub_eq_add_neg, neg_add, neg_neg, add_comm]
    rw [htail, add_neg_cancel]
  · intro i j; unfold m100_jointGreen12
    rw [mm_neg_r, ← m100_matMul_assoc S.L_21 (m100_matMul S.G_11 S.L_12) S.G_S22]
    have h4 : m100_matMul (m100_matMul S.L_21 (m100_matMul S.G_11 S.L_12)) S.G_S22 i j =
        m100_matMul (m100_matMul (m100_matMul S.L_21 S.G_11) S.L_12) S.G_S22 i j :=
      finSum_congr (fun k => congrArg (fun z => z * S.G_S22 k j) (hL21_A12 i k))
    rw [h4, add_comm, ← sub_eq_add_neg, ← mm_sub_l]; exact h22 i j
/-- **Flagship Theorem 6 (`invented_m100_two_step_chained_kron_schur_associativity_theorem`)**: Eliminating interior cluster `I₁` then `I₂` sequentially yields the EXACT SAME boundary DtN matrix and operator as eliminating `(I₁ ∪ I₂)` simultaneously! -/
theorem invented_m100_two_step_chained_kron_schur_associativity_theorem {B I1 I2 : Nat} (S : m100_ThreeBlockKronSystem F B I1 I2) :
    (∀ a b : Fin B, m100_sequentialKronDtN S a b = m100_simultaneousKronDtN S a b) ∧
    (∀ (v_B : Fin B → F) (a : Fin B),
      m100_matVec (m100_sequentialKronDtN S) v_B a = m100_matVec (m100_simultaneousKronDtN S) v_B a) := by
  have mm_add_l : ∀ {R M C : Nat} (X Y : Fin R → Fin M → F) (A : Fin M → Fin C → F) r c,
      m100_matMul (fun row m => X row m + Y row m) A r c = m100_matMul X A r c + m100_matMul Y A r c := by
    intro R M C X Y A r c; unfold m100_matMul; rw [← finSum_add]; exact finSum_congr (fun _ => add_mul _ _ _)
  have mm_add_r : ∀ {R M C : Nat} (A : Fin R → Fin M → F) (X Y : Fin M → Fin C → F) r c,
      m100_matMul A (fun m col => X m col + Y m col) r c = m100_matMul A X r c + m100_matMul A Y r c := by
    intro R M C A X Y r c; unfold m100_matMul; rw [← finSum_add]; exact finSum_congr (fun _ => mul_add _ _ _)
  have mm_sub_r : ∀ {R M C : Nat} (A : Fin R → Fin M → F) (X Y : Fin M → Fin C → F) r c,
      m100_matMul A (fun m col => X m col - Y m col) r c = m100_matMul A X r c - m100_matMul A Y r c := by
    intro R M C A X Y r c; unfold m100_matMul; rw [← finSum_sub]; exact finSum_congr (fun _ => mul_sub _ _ _)
  have mm_sub_l : ∀ {R M C : Nat} (X Y : Fin R → Fin M → F) (A : Fin M → Fin C → F) r c,
      m100_matMul (fun row m => X row m - Y row m) A r c = m100_matMul X A r c - m100_matMul Y A r c := by
    intro R M C X Y A r c; unfold m100_matMul; rw [← finSum_sub]; exact finSum_congr (fun _ => sub_mul _ _ _)
  have mm_neg_l : ∀ {R M C : Nat} (X : Fin R → Fin M → F) (A : Fin M → Fin C → F) r c,
      m100_matMul (fun row m => -(X row m)) A r c = -(m100_matMul X A r c) := by
    intro R M C X A r c; unfold m100_matMul; rw [← finSum_neg]; exact finSum_congr (fun _ => neg_mul _ _)
  have mm_neg_r : ∀ {R M C : Nat} (A : Fin R → Fin M → F) (X : Fin M → Fin C → F) r c,
      m100_matMul A (fun m col => -(X m col)) r c = -(m100_matMul A X r c) := by
    intro R M C A X r c; unfold m100_matMul; rw [← finSum_neg]; exact finSum_congr (fun _ => mul_neg _ _)
  have hmat : ∀ a b : Fin B, m100_sequentialKronDtN S a b = m100_simultaneousKronDtN S a b := by
    intro a b; unfold m100_sequentialKronDtN m100_simultaneousKronDtN m100_jointGreen11 m100_jointGreen12 m100_jointGreen21; dsimp
    let A12 := m100_matMul S.G_11 S.L_12; let A21 := m100_matMul S.L_21 S.G_11; let W := m100_matMul S.G_S22 A21
    let T0 := m100_matMul S.L_B1 (m100_matMul S.G_11 S.L_1B) a b
    let T11 := m100_matMul S.L_B1 (m100_matMul (m100_matMul A12 W) S.L_1B) a b
    let T12 := m100_matMul S.L_B1 (m100_matMul (m100_matMul A12 S.G_S22) S.L_2B) a b
    let T21 := m100_matMul S.L_B2 (m100_matMul W S.L_1B) a b
    let T22 := m100_matMul S.L_B2 (m100_matMul S.G_S22 S.L_2B) a b
    have hT0 : m100_matMul (m100_matMul S.L_B1 S.G_11) S.L_1B a b = T0 := m100_matMul_assoc S.L_B1 S.G_11 S.L_1B a b
    have h_inner_G : ∀ (i : Fin I2) (y : Fin B),
        m100_matMul S.G_S22 (fun r col => S.L_2B r col - m100_matMul A21 S.L_1B r col) i y =
        m100_matMul S.G_S22 S.L_2B i y - m100_matMul W S.L_1B i y := by
      intro i y; rw [mm_sub_r, ← m100_matMul_assoc S.G_S22 A21 S.L_1B]
    have h_step2 :
        m100_matMul (fun x j => S.L_B2 x j - m100_matMul (m100_matMul S.L_B1 S.G_11) S.L_12 x j)
          (m100_matMul S.G_S22 (fun i y => S.L_2B i y - m100_matMul A21 S.L_1B i y)) a b =
        (T22 - T21) - (T12 - T11) := by
      rw [mm_sub_l]
      have p1 : m100_matMul S.L_B2 (m100_matMul S.G_S22 (fun i y => S.L_2B i y - m100_matMul A21 S.L_1B i y)) a b = T22 - T21 := by
        have hc : m100_matMul S.L_B2 (m100_matMul S.G_S22 (fun i y => S.L_2B i y - m100_matMul A21 S.L_1B i y)) a b =
            m100_matMul S.L_B2 (fun i y => m100_matMul S.G_S22 S.L_2B i y - m100_matMul W S.L_1B i y) a b :=
          finSum_congr (fun i => congrArg (fun z => S.L_B2 a i * z) (h_inner_G i b))
        rw [hc, mm_sub_r]
      have p2 : m100_matMul (m100_matMul (m100_matMul S.L_B1 S.G_11) S.L_12)
          (m100_matMul S.G_S22 (fun i y => S.L_2B i y - m100_matMul A21 S.L_1B i y)) a b = T12 - T11 := by
        have hc0 : m100_matMul (m100_matMul (m100_matMul S.L_B1 S.G_11) S.L_12)
            (m100_matMul S.G_S22 (fun i y => S.L_2B i y - m100_matMul A21 S.L_1B i y)) a b =
            m100_matMul (m100_matMul S.L_B1 A12) (fun i y => m100_matMul S.G_S22 S.L_2B i y - m100_matMul W S.L_1B i y) a b :=
          finSum_congr (fun j => by rw [m100_matMul_assoc S.L_B1 S.G_11 S.L_12 a j, h_inner_G j b])
        rw [hc0, mm_sub_r, m100_matMul_assoc S.L_B1 A12 (m100_matMul S.G_S22 S.L_2B), m100_matMul_assoc S.L_B1 A12 (m100_matMul W S.L_1B)]
        have hr1 : m100_matMul S.L_B1 (m100_matMul A12 (m100_matMul S.G_S22 S.L_2B)) a b = T12 :=
          finSum_congr (fun m => congrArg (fun z => S.L_B1 a m * z) (m100_matMul_assoc A12 S.G_S22 S.L_2B m b).symm)
        have hr2 : m100_matMul S.L_B1 (m100_matMul A12 (m100_matMul W S.L_1B)) a b = T11 :=
          finSum_congr (fun m => congrArg (fun z => S.L_B1 a m * z) (m100_matMul_assoc A12 W S.L_1B m b).symm)
        rw [hr1, hr2]
      rw [p1, p2]
    have q1 : m100_matMul S.L_B1 (m100_matMul (fun i j => S.G_11 i j + m100_matMul A12 W i j) S.L_1B) a b = T0 + T11 := by
      have hc : m100_matMul S.L_B1 (m100_matMul (fun i j => S.G_11 i j + m100_matMul A12 W i j) S.L_1B) a b =
          m100_matMul S.L_B1 (fun i y => m100_matMul S.G_11 S.L_1B i y + m100_matMul (m100_matMul A12 W) S.L_1B i y) a b :=
        finSum_congr (fun i => congrArg (fun z => S.L_B1 a i * z) (mm_add_l S.G_11 (m100_matMul A12 W) S.L_1B i b))
      rw [hc, mm_add_r]
    have q2 : m100_matMul S.L_B1 (m100_matMul (fun i j => -(m100_matMul A12 S.G_S22 i j)) S.L_2B) a b = -T12 := by
      have hc : m100_matMul S.L_B1 (m100_matMul (fun i j => -(m100_matMul A12 S.G_S22 i j)) S.L_2B) a b =
          m100_matMul S.L_B1 (fun i y => -(m100_matMul (m100_matMul A12 S.G_S22) S.L_2B i y)) a b :=
        finSum_congr (fun i => congrArg (fun z => S.L_B1 a i * z) (mm_neg_l (m100_matMul A12 S.G_S22) S.L_2B i b))
      rw [hc, mm_neg_r]
    have q3 : m100_matMul S.L_B2 (m100_matMul (fun i j => -(W i j)) S.L_1B) a b = -T21 := by
      have hc : m100_matMul S.L_B2 (m100_matMul (fun i j => -(W i j)) S.L_1B) a b =
          m100_matMul S.L_B2 (fun i y => -(m100_matMul W S.L_1B i y)) a b :=
        finSum_congr (fun i => congrArg (fun z => S.L_B2 a i * z) (mm_neg_l W S.L_1B i b))
      rw [hc, mm_neg_r]
    change (S.L_BB a b - m100_matMul (m100_matMul S.L_B1 S.G_11) S.L_1B a b) -
      m100_matMul (fun x j => S.L_B2 x j - m100_matMul (m100_matMul S.L_B1 S.G_11) S.L_12 x j)
        (m100_matMul S.G_S22 (fun i y => S.L_2B i y - m100_matMul A21 S.L_1B i y)) a b =
      S.L_BB a b -
        ((m100_matMul S.L_B1 (m100_matMul (fun i j => S.G_11 i j + m100_matMul A12 W i j) S.L_1B) a b +
          m100_matMul S.L_B1 (m100_matMul (fun i j => -(m100_matMul A12 S.G_S22 i j)) S.L_2B) a b) +
         (m100_matMul S.L_B2 (m100_matMul (fun i j => -(W i j)) S.L_1B) a b + T22))
    rw [hT0, h_step2, q1, q2, q3,
        sub_eq_add_neg (S.L_BB a b) T0, sub_eq_add_neg (S.L_BB a b + (-T0)),
        sub_eq_add_neg (T22 - T21) (T12 - T11), sub_eq_add_neg T22 T21, sub_eq_add_neg T12 T11,
        neg_add (T22 + (-T21)) (-(T12 + (-T11))), neg_neg (T12 + (-T11)), neg_add T22 (-T21), neg_neg T21,
        sub_eq_add_neg (S.L_BB a b), neg_add ((T0 + T11) + (-T12)) ((-T21) + T22),
        neg_add (T0 + T11) (-T12), neg_add T0 T11, neg_neg T12, neg_add (-T21) T22, neg_neg T21,
        add_assoc (S.L_BB a b)]
    apply congrArg (fun z => S.L_BB a b + z)
    rw [add_comm ((-T22) + T21) (T12 + (-T11)), add_comm (-T22) T21, add_comm T12 (-T11), ← add_assoc (-T0) ((-T11) + T12) (T21 + (-T22)), ← add_assoc (-T0) (-T11) T12]
  exact ⟨hmat, fun v_B a => finSum_congr (fun b => congrArg (fun z => z * v_B b) (hmat a b))⟩

/-! ### Section 100.6: Transmission-Line `ABCD` Identity Metamaterial Cloak (`Zero Reflection & Zero Phase`) -/
/-- Two-port transmission-line cascade `ABCD` transfer matrix `[[A, B], [C, D]]`. -/
structure m100_ABCDMatrix (F : Type u) where
  A : F
  B : F
  C : F
  D : F
/-- Invisible identity `ABCD` matrix `[[1, 0], [0, 1]]` (`V_out = V_in, I_out = I_in`). -/
def m100_abcdId : m100_ABCDMatrix F := { A := 1, B := 0, C := 0, D := 1 }
/-- Cascade product `M₁ · M₂` of two `ABCD` two-port transmission cells. -/
def m100_abcdMul (M1 M2 : m100_ABCDMatrix F) : m100_ABCDMatrix F :=
  { A := M1.A * M2.A + M1.B * M2.C, B := M1.A * M2.B + M1.B * M2.D
    C := M1.C * M2.A + M1.D * M2.C, D := M1.C * M2.B + M1.D * M2.D }
/-- Series impedance element `[[1, Z], [0, 1]]`. -/
def m100_abcdSeries (Z : F) : m100_ABCDMatrix F := { A := 1, B := Z, C := 0, D := 1 }
/-- Shunt admittance element `[[1, 0], [Y, 1]]`. -/
def m100_abcdShunt (Y : F) : m100_ABCDMatrix F := { A := 1, B := 0, C := Y, D := 1 }
/-- Three-element `T` metamaterial cell `(Z₁, Y_shunt, Z₂)`. -/
def m100_abcdTee (Z1 Y Z2 : F) : m100_ABCDMatrix F :=
  m100_abcdMul (m100_abcdSeries Z1) (m100_abcdMul (m100_abcdShunt Y) (m100_abcdSeries Z2))
/-- Three-element `Π` metamaterial cell `(Y₁, Z_series, Y₂)`. -/
def m100_abcdPi (Y1 Z Y2 : F) : m100_ABCDMatrix F :=
  m100_abcdMul (m100_abcdShunt Y1) (m100_abcdMul (m100_abcdSeries Z) (m100_abcdShunt Y2))
/-- Scattering-matrix normalization denominator `Δ_S = A + B / Z₀ + C · Z₀ + D`. -/
def m100_abcdScatterDenom (M : m100_ABCDMatrix F) (Z0 : F) : F := ((M.A + M.B / Z0) + M.C * Z0) + M.D
/-- Reflection coefficient `S₁₁ = (A + B / Z₀ - C · Z₀ - D) / Δ_S`. -/
def m100_abcdS11 (M : m100_ABCDMatrix F) (Z0 : F) : F :=
  (((M.A + M.B / Z0) - M.C * Z0) - M.D) / m100_abcdScatterDenom M Z0
/-- Forward wave transmission coefficient `S₂₁ = 2 / Δ_S` (`S₂₁ = 1` implies zero loss AND zero phase delay). -/
def m100_abcdS21 (M : m100_ABCDMatrix F) (Z0 : F) : F := (2 : F) / m100_abcdScatterDenom M Z0
/-- Exact scattering transparency of `ABCD = [[1, 0], [0, 1]]` (`S₁₁ = 0, S₂₁ = 1`), vs. reflection of `Z_defect ≠ 0`. -/
theorem m100_abcd_id_zero_reflection_unit_transmission (Z0 Z_defect : F) (hZ0 : Z0 ≠ 0) :
    m100_abcdS11 m100_abcdId Z0 = 0 ∧
    m100_abcdS21 m100_abcdId Z0 = 1 ∧
    (Z_defect ≠ 0 → m100_abcdScatterDenom (m100_abcdSeries Z_defect) Z0 ≠ 0 →
      m100_abcdS11 (m100_abcdSeries Z_defect) Z0 ≠ 0) := by
  have hz_div : (0 : F) / Z0 = 0 := by rw [div_eq_mul_inv, zero_mul]
  have hdenom_id : m100_abcdScatterDenom m100_abcdId Z0 = 2 := by
    unfold m100_abcdScatterDenom m100_abcdId; dsimp; rw [hz_div, zero_mul, add_zero, add_zero]; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold m100_abcdS11; rw [hdenom_id]; unfold m100_abcdId; dsimp
    rw [hz_div, zero_mul, add_zero, sub_zero, sub_self, div_eq_mul_inv, zero_mul]
  · unfold m100_abcdS21; rw [hdenom_id, div_eq_mul_inv, mul_inv_cancel two_ne_zero]
  · intro hdef hden hs11
    have hs_eq : m100_abcdS11 (m100_abcdSeries Z_defect) Z0 =
        (Z_defect / Z0) / m100_abcdScatterDenom (m100_abcdSeries Z_defect) Z0 := by
      show (((1 + Z_defect / Z0) - 0 * Z0) - 1) / m100_abcdScatterDenom (m100_abcdSeries Z_defect) Z0 = _
      rw [zero_mul, sub_zero, add_comm (1 : F) (Z_defect / Z0), add_sub_cancel]
    rw [hs_eq] at hs11
    have hnum0 : Z_defect / Z0 = 0 := by rw [← div_mul_cancel (Z_defect / Z0) hden, hs11, zero_mul]
    have hZ0_eq : Z_defect = 0 := by rw [← div_mul_cancel Z_defect hZ0, hnum0, zero_mul]
    exact hdef hZ0_eq
/-- **Flagship Theorem 7 (`invented_m100_transmission_line_abcd_identity_cloak_zero_phase_zero_reflection`)**: Both the symmetric split series cloak `(-Z_defect/2, Z_defect, -Z_defect/2)` and the universal 3-element `Π((1 - A_t)/B_t, -B_t, (1 - D_t)/B_t)` metamaterial cloak around ANY reciprocal defective 2-port cell yield `ABCD = [[1, 0], [0, 1]]` (`S₁₁ = 0, S₂₁ = 1`, zero reflection AND zero phase delay)! -/
theorem invented_m100_transmission_line_abcd_identity_cloak_zero_phase_zero_reflection (Z0 Z_defect : F) (hZ0 : Z0 ≠ 0) :
    let M_split_cloaked :=
      m100_abcdMul (m100_abcdSeries (-(Z_defect / 2)))
        (m100_abcdMul (m100_abcdSeries Z_defect) (m100_abcdSeries (-(Z_defect / 2))))
    M_split_cloaked = m100_abcdId ∧
    m100_abcdS11 M_split_cloaked Z0 = 0 ∧
    m100_abcdS21 M_split_cloaked Z0 = 1 ∧
    (∀ M_def : m100_ABCDMatrix F,
      M_def.A * M_def.D - M_def.B * M_def.C = 1 →
      M_def.B ≠ 0 →
      let M_pi_cloak := m100_abcdPi ((1 - M_def.A) / M_def.B) (-M_def.B) ((1 - M_def.D) / M_def.B)
      m100_abcdMul M_def M_pi_cloak = m100_abcdId ∧
      m100_abcdS11 (m100_abcdMul M_def M_pi_cloak) Z0 = 0 ∧
      m100_abcdS21 (m100_abcdMul M_def M_pi_cloak) Z0 = 1) := by
  dsimp
  have hseries_add : ∀ Z1 Z2 : F,
      m100_abcdMul (m100_abcdSeries Z1) (m100_abcdSeries Z2) = m100_abcdSeries (Z1 + Z2) := by
    intro Z1 Z2
    show ({ A := (1 : F) * 1 + Z1 * 0, B := (1 : F) * Z2 + Z1 * 1,
            C := (0 : F) * 1 + (1 : F) * 0, D := (0 : F) * Z2 + (1 : F) * 1 } : m100_ABCDMatrix F) =
         { A := 1, B := Z1 + Z2, C := 0, D := 1 }
    have cA : (1 : F) * 1 + Z1 * 0 = 1 := by rw [mul_one, mul_zero, add_zero]
    have cB : (1 : F) * Z2 + Z1 * 1 = Z1 + Z2 := by rw [one_mul, mul_one, add_comm]
    have cC : (0 : F) * 1 + (1 : F) * 0 = 0 := by rw [zero_mul, mul_zero, add_zero]
    have cD : (0 : F) * Z2 + (1 : F) * 1 = 1 := by rw [zero_mul, mul_one, zero_add]
    rw [cA, cB, cC, cD]
  have hhalf_sum : (-(Z_defect / 2)) + (Z_defect + (-(Z_defect / 2))) = 0 := by
    have h2 : (Z_defect / 2) + (Z_defect / 2) = Z_defect := by
      rw [m100_div_add_div_same]
      have hdbl : Z_defect + Z_defect = Z_defect * 2 := by
        show Z_defect + Z_defect = Z_defect * (1 + 1); rw [mul_add, mul_one]
      rw [hdbl, mul_div_cancel_right _ two_ne_zero]
    rw [add_comm (-(Z_defect / 2)) (Z_defect + (-(Z_defect / 2))), add_assoc, ← neg_add, h2, add_neg_cancel]
  have hsplit_id :
      m100_abcdMul (m100_abcdSeries (-(Z_defect / 2)))
        (m100_abcdMul (m100_abcdSeries Z_defect) (m100_abcdSeries (-(Z_defect / 2)))) = m100_abcdId := by
    rw [hseries_add Z_defect (-(Z_defect / 2)), hseries_add (-(Z_defect / 2)), hhalf_sum]; rfl
  have hsc := m100_abcd_id_zero_reflection_unit_transmission Z0 Z_defect hZ0
  refine ⟨hsplit_id, ?_, ?_, ?_⟩
  · rw [hsplit_id]; exact hsc.1
  · rw [hsplit_id]; exact hsc.2.1
  · intro M_def hdet hB
    let Y1 := (1 - M_def.A) / M_def.B
    let Y2 := (1 - M_def.D) / M_def.B
    have hpi_inv : m100_abcdPi Y1 (-M_def.B) Y2 =
        { A := M_def.D, B := -M_def.B, C := -M_def.C, D := M_def.A } := by
      have hstep1 : m100_abcdMul (m100_abcdSeries (-M_def.B)) (m100_abcdShunt Y2) =
          { A := M_def.D, B := -M_def.B, C := Y2, D := 1 } := by
        show ({ A := (1 : F) * 1 + (-M_def.B) * Y2, B := (1 : F) * 0 + (-M_def.B) * 1,
                C := (0 : F) * 1 + (1 : F) * Y2, D := (0 : F) * 0 + (1 : F) * 1 } : m100_ABCDMatrix F) = _
        have sA : (1 : F) * 1 + (-M_def.B) * Y2 = M_def.D := by
          unfold Y2; rw [mul_one, neg_mul, mul_div_cancel_left _ hB, sub_eq_add_neg (1 : F) M_def.D,
                         neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
        have sB : (1 : F) * 0 + (-M_def.B) * 1 = -M_def.B := by rw [mul_zero, mul_one, zero_add]
        have sC : (0 : F) * 1 + (1 : F) * Y2 = Y2 := by rw [zero_mul, one_mul, zero_add]
        have sD : (0 : F) * 0 + (1 : F) * 1 = 1 := by rw [mul_zero, mul_one, zero_add]
        rw [sA, sB, sC, sD]
      unfold m100_abcdPi; rw [hstep1]
      show ({ A := (1 : F) * M_def.D + (0 : F) * Y2, B := (1 : F) * (-M_def.B) + (0 : F) * 1,
              C := Y1 * M_def.D + (1 : F) * Y2, D := Y1 * (-M_def.B) + (1 : F) * 1 } : m100_ABCDMatrix F) = _
      have tA : (1 : F) * M_def.D + (0 : F) * Y2 = M_def.D := by rw [one_mul, zero_mul, add_zero]
      have tB : (1 : F) * (-M_def.B) + (0 : F) * 1 = -M_def.B := by rw [one_mul, zero_mul, add_zero]
      have tC : Y1 * M_def.D + (1 : F) * Y2 = -M_def.C := by
        rw [one_mul]; unfold Y1 Y2
        rw [mul_comm ((1 - M_def.A) / M_def.B) M_def.D, m100_mul_div_assoc M_def.D (1 - M_def.A) M_def.B, m100_div_add_div_same]
        apply eq_of_mul_right_cancel hB
        rw [div_mul_cancel _ hB, neg_mul, mul_sub M_def.D 1 M_def.A, mul_one,
            add_comm (M_def.D - M_def.D * M_def.A) (1 - M_def.D),
            sub_add_sub_cancel 1 M_def.D (M_def.D * M_def.A), mul_comm M_def.D M_def.A,
            ← hdet, sub_eq_add_neg (M_def.A * M_def.D) (M_def.B * M_def.C),
            add_comm (M_def.A * M_def.D) (-(M_def.B * M_def.C)), add_sub_cancel, mul_comm M_def.B M_def.C]
      have tD : Y1 * (-M_def.B) + (1 : F) * 1 = M_def.A := by
        unfold Y1; rw [mul_one, mul_neg, div_mul_cancel _ hB, add_comm, sub_eq_add_neg (1 : F) M_def.A,
                       neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
      rw [tA, tB, tC, tD]
    have hmul_id : m100_abcdMul M_def (m100_abcdPi Y1 (-M_def.B) Y2) = m100_abcdId := by
      rw [hpi_inv]; unfold m100_abcdMul m100_abcdId; dsimp
      have c1 : M_def.A * M_def.D + M_def.B * (-M_def.C) = 1 := by rw [mul_neg, ← sub_eq_add_neg]; exact hdet
      have c2 : M_def.A * (-M_def.B) + M_def.B * M_def.A = 0 := by rw [mul_neg, mul_comm M_def.B M_def.A, neg_add_cancel]
      have c3 : M_def.C * M_def.D + M_def.D * (-M_def.C) = 0 := by rw [mul_neg, mul_comm M_def.D M_def.C, add_neg_cancel]
      have c4 : M_def.C * (-M_def.B) + M_def.D * M_def.A = 1 := by
        rw [mul_neg, add_comm, ← sub_eq_add_neg, mul_comm M_def.D M_def.A, mul_comm M_def.C M_def.B]; exact hdet
      rw [c1, c2, c3, c4]
    refine ⟨hmul_id, ?_, ?_⟩
    · rw [hmul_id]; exact hsc.1
    · rw [hmul_id]; exact hsc.2.1

/-! ### Section 100.7: DC Magnetic Flux Concentrator & Antimagnet Bilayer Cloak Duality -/
/-- Two-shell discrete radial/azimuthal bilayer resistor or magnetic-reluctance cloak `(R_inner, R_outer, R_homog)`. -/
structure m100_BilayerRadialCloak (F : Type u) where
  R_inner : F
  R_outer : F
  R_homog : F
/-- Discrete Bartlett-lattice effective dipole input resistance of the 2-shell bilayer cell. -/
def m100_bilayerDipoleInputResistance (b : m100_BilayerRadialCloak F) : F :=
  (b.R_homog * (b.R_inner + b.R_outer) + 2 * (b.R_inner * b.R_outer)) / (2 * b.R_homog + (b.R_inner + b.R_outer))
/-- Normalized external dipole field-distortion / scattering factor `(R_inner R_outer - R_homog²) / (R_inner R_outer + R_homog²)`. -/
def m100_bilayerDipoleDistortion (b : m100_BilayerRadialCloak F) : F :=
  (b.R_inner * b.R_outer - sq b.R_homog) / (b.R_inner * b.R_outer + sq b.R_homog)
/-- Exact mismatch formula `R_in - R_homog = 2 (R_inner R_outer - R_homog²) / (2 R_homog + R_inner + R_outer)`. -/
theorem m100_bilayer_lattice_input_resistance_diff (b : m100_BilayerRadialCloak F) (hden : 2 * b.R_homog + (b.R_inner + b.R_outer) ≠ 0) :
    m100_bilayerDipoleInputResistance b - b.R_homog =
      (2 * (b.R_inner * b.R_outer - sq b.R_homog)) / (2 * b.R_homog + (b.R_inner + b.R_outer)) := by
  unfold m100_bilayerDipoleInputResistance sq; apply eq_of_mul_right_cancel hden
  rw [sub_mul, div_mul_cancel _ hden, div_mul_cancel _ hden,
      mul_add b.R_homog (2 * b.R_homog) (b.R_inner + b.R_outer),
      ← mul_assoc b.R_homog 2 b.R_homog, mul_comm b.R_homog 2, mul_assoc 2 b.R_homog b.R_homog,
      add_comm (2 * (b.R_homog * b.R_homog)), ← sub_add_sub_comm, sub_self, zero_add, ← mul_sub]
/-- **Flagship Theorem 8 (`invented_m100_dc_magnetic_flux_concentrator_and_antimagnet_bilayer_cloak_duality`)**: The dual 2-shell radial/reluctance bilayer `(R_inner = α R_homog, R_outer = R_homog / α)` (`0 < α < 1`) satisfies `0 < R_inner < R_homog < R_outer`, `R_inner · R_outer = sq R_homog`, `R_in = R_homog`, zero external dipole distortion, AND zero core voltage gradient when the inner core is shielded! -/
theorem invented_m100_dc_magnetic_flux_concentrator_and_antimagnet_bilayer_cloak_duality (R_homog alpha G_core v_core_1 v_core_2 : F)
    (hRh : (0 : F) < R_homog) (ha_pos : (0 : F) < alpha) (ha_lt1 : alpha < 1)
    (hGcore : (0 : F) < G_core) (h_shielded_core_kcl : G_core * (v_core_1 - v_core_2) = 0) :
    let b : m100_BilayerRadialCloak F :=
      { R_inner := alpha * R_homog, R_outer := R_homog / alpha, R_homog := R_homog }
    ((0 : F) < b.R_inner ∧ b.R_inner < b.R_homog ∧ b.R_homog < b.R_outer) ∧
    b.R_inner * b.R_outer = sq b.R_homog ∧
    m100_bilayerDipoleInputResistance b = b.R_homog ∧
    m100_bilayerDipoleDistortion b = 0 ∧
    (v_core_1 - v_core_2 = 0 ∧ v_core_1 = v_core_2) := by
  dsimp
  have ha_ne : alpha ≠ 0 := ne_of_gt ha_pos
  have hRin_pos : (0 : F) < alpha * R_homog := OrderedField.mul_pos ha_pos hRh
  have hRout_pos : (0 : F) < R_homog / alpha := div_pos hRh ha_pos
  have hRin_lt : alpha * R_homog < R_homog := by
    have hm := mul_lt_mul_of_pos_right ha_lt1 hRh; rw [one_mul] at hm; exact hm
  have hRout_gt : R_homog < R_homog / alpha := by
    have hm := mul_lt_mul_of_pos_left ha_lt1 hRout_pos
    rw [mul_one, mul_comm (R_homog / alpha) alpha, mul_div_cancel_left _ ha_ne] at hm; exact hm
  have hgeom : (alpha * R_homog) * (R_homog / alpha) = sq R_homog := by
    unfold sq; rw [mul_comm alpha R_homog, mul_assoc R_homog alpha (R_homog / alpha), mul_div_cancel_left R_homog ha_ne]
  have hden_pos := add_pos (OrderedField.mul_pos two_pos hRh) (add_pos hRin_pos hRout_pos)
  have hRin_eq : m100_bilayerDipoleInputResistance
      { R_inner := alpha * R_homog, R_outer := R_homog / alpha, R_homog := R_homog } = R_homog := by
    apply sub_eq_zero_iff.mp
    rw [m100_bilayer_lattice_input_resistance_diff _ (ne_of_gt hden_pos)]; dsimp
    rw [hgeom, sub_self, mul_zero, div_eq_mul_inv, zero_mul]
  have hdist0 : m100_bilayerDipoleDistortion
      { R_inner := alpha * R_homog, R_outer := R_homog / alpha, R_homog := R_homog } = 0 := by
    unfold m100_bilayerDipoleDistortion; dsimp; rw [hgeom, sub_self, div_eq_mul_inv, zero_mul]
  have hgrad0 : v_core_1 - v_core_2 = 0 := by
    rw [← one_mul (v_core_1 - v_core_2), ← inv_mul_cancel (ne_of_gt hGcore), mul_assoc, h_shielded_core_kcl, mul_zero]
  exact ⟨⟨hRin_pos, hRin_lt, hRout_gt⟩, hgeom, hRin_eq, hdist0, ⟨hgrad0, sub_eq_zero_iff.mp hgrad0⟩⟩

/-! ### Section 100.8: Passive Rayleigh-Dirichlet Monotonicity No-Go Theorem -/
/-- Total Rayleigh-Dirichlet Joule energy `E(g, φ) = ∑_{e < E} g(e) · (d⁰ φ(e))²` on a `CircuitGraph V E`. -/
def m100_graphDirichletEnergy {V E : Nat} (G : CircuitGraph V E) (g_edge : Fin E → F) (phi : Fin V → F) : F :=
  finSum E (fun e => g_edge e * sq (coboundary G phi e))
/-- **Thomson-Dirichlet Variational Minimality Principle** derived purely from `discrete_green_gauss` and KCL. -/
theorem m100_thomson_dirichlet_variational_minimality {V E : Nat} (G : CircuitGraph V E) (g_edge : Fin E → F) (hg_nn : ∀ e : Fin E, (0 : F) ≤ g_edge e)
    (phi_eq phi : Fin V → F)
    (h_kcl_orth : ∀ v : Fin V, (phi v - phi_eq v) * divergence G (fun e => g_edge e * coboundary G phi_eq e) v = 0) :
    m100_graphDirichletEnergy G g_edge phi_eq ≤ m100_graphDirichletEnergy G g_edge phi := by
  let delta : Fin V → F := fun v => phi v - phi_eq v
  let i_eq : Fin E → F := fun e => g_edge e * coboundary G phi_eq e
  have h_orth_edge : finSum E (fun e => coboundary G delta e * i_eq e) = 0 := by
    show dot (coboundary G delta) i_eq = 0
    rw [discrete_green_gauss G delta i_eq]; unfold dot
    rw [finSum_congr h_kcl_orth, finSum_zero]
  have hcob_split : ∀ e : Fin E, coboundary G phi e = coboundary G phi_eq e + coboundary G delta e := by
    intro e; unfold coboundary delta
    calc phi (G.src e) - phi (G.dst e)
      _ = (phi_eq (G.src e) + (phi (G.src e) - phi_eq (G.src e))) -
            (phi_eq (G.dst e) + (phi (G.dst e) - phi_eq (G.dst e))) := by
          rw [add_comm (phi_eq (G.src e)), sub_add_cancel, add_comm (phi_eq (G.dst e)), sub_add_cancel]
      _ = (phi_eq (G.src e) - phi_eq (G.dst e)) +
            ((phi (G.src e) - phi_eq (G.src e)) - (phi (G.dst e) - phi_eq (G.dst e))) := by
          rw [← sub_add_sub_comm]
  have hexpand : m100_graphDirichletEnergy G g_edge phi - m100_graphDirichletEnergy G g_edge phi_eq =
      m100_graphDirichletEnergy G g_edge delta := by
    unfold m100_graphDirichletEnergy
    have hterm : ∀ e : Fin E, g_edge e * sq (coboundary G phi e) - g_edge e * sq (coboundary G phi_eq e) =
        ((coboundary G delta e * i_eq e) + (coboundary G delta e * i_eq e)) + g_edge e * sq (coboundary G delta e) := by
      intro e; rw [hcob_split e]
      let a := coboundary G phi_eq e; let d := coboundary G delta e
      change g_edge e * sq (a + d) - g_edge e * sq a = ((d * (g_edge e * a)) + (d * (g_edge e * a))) + g_edge e * sq d
      unfold sq
      have hsq_ad : (a + d) * (a + d) - a * a = (d * a + d * a) + d * d := by
        rw [mul_add (a + d) a d, add_mul, add_mul, mul_comm a d, add_assoc (a * a) (d * a), add_comm (a * a), add_sub_cancel, ← add_assoc (d * a) (d * a) (d * d)]
      rw [← mul_sub, hsq_ad, mul_add, mul_add, ← mul_assoc (g_edge e) d a, mul_comm (g_edge e) d, mul_assoc d (g_edge e) a]
    rw [← finSum_sub, finSum_congr hterm, finSum_add, finSum_add, h_orth_edge, add_zero, zero_add]
  apply hyst_sub_nonneg_iff.mp; rw [hexpand]
  exact finSum_nonneg E _ (fun e => mul_nonneg (hg_nn e) (sq_nonneg _))
/-- **Flagship Theorem 9 (`invented_m100_passive_monotonicity_impossibility_of_all_port_positive_resistor_cloak_nogo`)**: If an obstacle satisfies `G_host(e) ≤ G_obj(e)` everywhere and `G_host(e₀) < G_obj(e₀)` on an energized edge `e₀`, NO purely passive positive-resistor cloak (`ΔG_cloak ≥ 0`) can restore `v_B^T Λ_cloaked v_B = v_B^T Λ_host v_B`! -/
theorem invented_m100_passive_monotonicity_impossibility_of_all_port_positive_resistor_cloak_nogo
    {V E B : Nat} (G : CircuitGraph V E) (G_host G_obj dG_cloak : Fin E → F)
    (v_B Λ_host_vB Λ_cloaked_vB : Fin B → F) (phi_host phi_cloaked : Fin V → F)
    (h_host_nn : ∀ e : Fin E, (0 : F) ≤ G_host e) (h_obj_ge : ∀ e : Fin E, G_host e ≤ G_obj e)
    (e0 : Fin E) (h_strict_e0 : G_host e0 < G_obj e0) (h_energized_e0 : coboundary G phi_cloaked e0 ≠ 0)
    (h_host_kcl_orth : ∀ v : Fin V, (phi_cloaked v - phi_host v) *
      divergence G (fun e => G_host e * coboundary G phi_host e) v = 0)
    (h_host_dtn_energy : dot v_B Λ_host_vB = m100_graphDirichletEnergy G G_host phi_host)
    (h_cloaked_dtn_energy : dot v_B Λ_cloaked_vB =
      m100_graphDirichletEnergy G (fun e => G_obj e + dG_cloak e) phi_cloaked) :
    ((∀ e : Fin E, (0 : F) ≤ dG_cloak e) → dot v_B Λ_host_vB < dot v_B Λ_cloaked_vB) ∧
    (dot v_B Λ_cloaked_vB = dot v_B Λ_host_vB → ¬ (∀ e : Fin E, (0 : F) ≤ dG_cloak e)) := by
  have hstrict : (∀ e : Fin E, (0 : F) ≤ dG_cloak e) → dot v_B Λ_host_vB < dot v_B Λ_cloaked_vB := by
    intro hdG_nn
    have hvar := m100_thomson_dirichlet_variational_minimality G G_host h_host_nn phi_host phi_cloaked h_host_kcl_orth
    let G_clk : Fin E → F := fun e => G_obj e + dG_cloak e
    have hdiff_pos : (0 : F) < m100_graphDirichletEnergy G G_clk phi_cloaked -
        m100_graphDirichletEnergy G G_host phi_cloaked := by
      unfold m100_graphDirichletEnergy; rw [← finSum_sub]
      have hcongr : finSum E (fun e => G_clk e * sq (coboundary G phi_cloaked e) - G_host e * sq (coboundary G phi_cloaked e)) =
          finSum E (fun e => (G_clk e - G_host e) * sq (coboundary G phi_cloaked e)) :=
        finSum_congr (fun e => (sub_mul _ _ _).symm)
      rw [hcongr]
      have hterm_nn : ∀ e : Fin E, (0 : F) ≤ (G_clk e - G_host e) * sq (coboundary G phi_cloaked e) := by
        intro e; have h1 := hyst_add_le_add (h_obj_ge e) (hdG_nn e); rw [add_zero] at h1
        exact mul_nonneg (hyst_sub_nonneg_iff.mpr h1) (sq_nonneg _)
      have hterm_pos : (0 : F) < (G_clk e0 - G_host e0) * sq (coboundary G phi_cloaked e0) := by
        have hsub : (G_obj e0 + dG_cloak e0) - G_host e0 = (G_obj e0 - G_host e0) + dG_cloak e0 := by
          rw [sub_eq_add_neg, add_assoc, add_comm (dG_cloak e0) (-G_host e0), ← add_assoc, ← sub_eq_add_neg]
        have hgap : (0 : F) < G_clk e0 - G_host e0 := by
          unfold G_clk; rw [hsub]; exact add_pos_of_pos_of_nonneg (sub_pos_of_lt h_strict_e0) (hdG_nn e0)
        exact OrderedField.mul_pos hgap (sq_pos_of_ne_zero h_energized_e0)
      exact finSum_pos_of_pos_at E _ hterm_nn e0 hterm_pos
    have hlt_clk := lt_of_sub_pos hdiff_pos
    rw [h_host_dtn_energy, h_cloaked_dtn_energy]
    cases (le_iff_lt_or_eq _ _).mp hvar with
    | inl hlt1 => exact OrderedField.lt_trans hlt1 hlt_clk
    | inr heq1 => rw [heq1]; exact hlt_clk
  refine ⟨hstrict, fun heq hdG_nn => ?_⟩
  have hlt := hstrict hdG_nn; rw [heq] at hlt; exact OrderedField.lt_irrefl _ hlt

/-! ### Section 100.9: Sensor Stealth Probe (`Zero-Backaction Measurement Cloak`) -/
/-- Shunt-perturbed `N × N` nodal admittance matrix when `(G_probe, G_comp)` are tapped at node `p : Fin N`. -/
def m100_probedNodalMatrix {N : Nat} (L_host : Fin N → Fin N → F) (p : Fin N) (G_probe G_comp : F) (i j : Fin N) : F :=
  L_host i j + (if i = p then (if j = p then G_probe + G_comp else 0) else 0)
/-- An uncloaked passive voltmeter tap (`G_probe ≠ 0`, `G_comp = 0`) at `v_host p ≠ 0` perturbs KCL by `G_probe v_host(p) ≠ 0`. -/
theorem m100_uncloaked_probe_loading_backaction {N : Nat} (L_host : Fin N → Fin N → F) (I_src v_host : Fin N → F) (p : Fin N) (G_probe : F)
    (h_host_kcl : ∀ i : Fin N, m100_matVec L_host v_host i = I_src i)
    (hGp : G_probe ≠ 0) (hvp : v_host p ≠ 0) :
    m100_matVec (m100_probedNodalMatrix L_host p G_probe 0) v_host p - I_src p = G_probe * v_host p ∧
    m100_matVec (m100_probedNodalMatrix L_host p G_probe 0) v_host p ≠ I_src p := by
  have hres : m100_matVec (m100_probedNodalMatrix L_host p G_probe 0) v_host p - I_src p = G_probe * v_host p := by
    have hsplit : m100_matVec (m100_probedNodalMatrix L_host p G_probe 0) v_host p =
        m100_matVec L_host v_host p + finSum N (fun j => if p = j then G_probe * v_host j else 0) := by
      unfold m100_matVec m100_probedNodalMatrix; rw [← finSum_add]
      apply finSum_congr; intro j; rw [if_pos rfl, add_zero, add_mul]
      cases (inferInstance : Decidable (p = j)) with
      | isTrue h => rw [if_pos h.symm, if_pos h]
      | isFalse h => rw [if_neg (fun h' => h h'.symm), if_neg h, zero_mul]
    rw [hsplit, finSum_ite_eq, h_host_kcl p, add_comm (I_src p), add_sub_cancel]
  refine ⟨hres, fun heq => ?_⟩
  have h0 : G_probe * v_host p = 0 := by rw [← hres, heq, sub_self]
  exact mul_ne_zero hGp hvp h0
/-- **Flagship Theorem 10 (`invented_m100_sensor_stealth_probe_zero_backaction_measurement_cloak`)**: Pairing a sensor tap `G_probe > 0` at node `p` with active shunt `G_comp = - G_probe` reads exact `v_host(p) = i_sensor / G_probe` while exerting **ZERO loading perturbation (`Δv = 0` everywhere)**! -/
theorem invented_m100_sensor_stealth_probe_zero_backaction_measurement_cloak {N : Nat} (L_host R_host : Fin N → Fin N → F)
    (h_left_inv : ∀ i j : Fin N, m100_matMul R_host L_host i j = m100_eye N i j)
    (I_src v_host : Fin N → F) (h_host_kcl : ∀ i : Fin N, m100_matVec L_host v_host i = I_src i)
    (p : Fin N) (G_probe : F) (hGp : (0 : F) < G_probe) :
    let G_comp := -G_probe
    let L_stealth := m100_probedNodalMatrix L_host p G_probe G_comp
    (∀ i j : Fin N, L_stealth i j = L_host i j) ∧
    (∀ i : Fin N, m100_matVec L_stealth v_host i = I_src i) ∧
    (∀ v : Fin N → F, (∀ i : Fin N, m100_matVec L_stealth v i = I_src i) →
      ∀ k : Fin N, v k = v_host k ∧ v k - v_host k = 0) ∧
    (let i_sensor := G_probe * v_host p; let i_comp := G_comp * v_host p
     i_sensor / G_probe = v_host p ∧ v_host p * (i_sensor + i_comp) = 0) := by
  dsimp
  have hL_eq : ∀ i j : Fin N, m100_probedNodalMatrix L_host p G_probe (-G_probe) i j = L_host i j := by
    intro i j; unfold m100_probedNodalMatrix; rw [add_neg_cancel]
    cases (inferInstance : Decidable (i = p)) with
    | isTrue hi =>
      rw [if_pos hi]
      cases (inferInstance : Decidable (j = p)) with
      | isTrue hj => rw [if_pos hj, add_zero]
      | isFalse hj => rw [if_neg hj, add_zero]
    | isFalse hi => rw [if_neg hi, add_zero]
  have hmv_eq : ∀ (x : Fin N → F) (i : Fin N),
      m100_matVec (m100_probedNodalMatrix L_host p G_probe (-G_probe)) x i = m100_matVec L_host x i :=
    fun x i => finSum_congr (fun j => congrArg (fun z => z * x j) (hL_eq i j))
  have huniq : ∀ v : Fin N → F,
      (∀ i : Fin N, m100_matVec (m100_probedNodalMatrix L_host p G_probe (-G_probe)) v i = I_src i) →
      ∀ k : Fin N, v k = v_host k ∧ v k - v_host k = 0 := by
    intro v hv k
    let dv : Fin N → F := fun j => v j - v_host j
    have hdiff_kcl : ∀ i : Fin N, m100_matVec L_host dv i = 0 := by
      intro i
      have hvi : m100_matVec L_host v i = I_src i := by rw [← hmv_eq v i, hv i]
      have hsub : m100_matVec L_host dv i = m100_matVec L_host v i - m100_matVec L_host v_host i := by
        unfold m100_matVec; rw [← finSum_sub]; exact finSum_congr (fun j => mul_sub _ _ _)
      rw [hsub, hvi, h_host_kcl i, sub_self]
    have hvk_sub0 : dv k = 0 := by
      calc dv k
        _ = m100_matVec (m100_eye N) dv k := ((m100_matMul_eye L_host dv).2.2 k).symm
        _ = m100_matVec (m100_matMul R_host L_host) dv k :=
            finSum_congr (fun j => congrArg (fun z => z * dv j) (h_left_inv k j).symm)
        _ = m100_matVec R_host (m100_matVec L_host dv) k := m100_matVec_matMul R_host L_host dv k
        _ = finSum N (fun _ => (0 : F)) :=
            finSum_congr (fun i => by rw [hdiff_kcl i, mul_zero])
        _ = 0 := finSum_zero N
    exact ⟨sub_eq_zero_iff.mp hvk_sub0, hvk_sub0⟩
  refine ⟨hL_eq, fun i => by rw [hmv_eq, h_host_kcl i], huniq, ?_, ?_⟩
  · rw [mul_comm G_probe (v_host p), mul_div_cancel_right _ (ne_of_gt hGp)]
  · rw [← add_mul, add_neg_cancel, zero_mul, mul_zero]

/-! ### Section 100.10: Arbitrary-Depth `K`-Layer Nested "Russian-Doll" Cloaked Topologies -/
/-- Specification of a single nested Calderón cloaked target layer on `B` boundary ports. -/
structure m100_NestedCalderonShell (F : Type u) (B : Nat) where
  g_bg     : Fin B → F
  g_target : Fin B → F
  G_leak   : F
/-- Recursive `K`-layer nested Russian-doll multi-port `DtN` operator starting from baseline `Λ₀`. -/
def m100_russianDollDtN {B : Nat} (Lambda0 : (Fin B → F) → (Fin B → F))
    (shells : Nat → m100_NestedCalderonShell F B) : Nat → (Fin B → F) → (Fin B → F)
  | 0, v => Lambda0 v
  | k + 1, v => fun a =>
      m100_russianDollDtN Lambda0 shells k v a +
        (m100_cloakedTargetDtN (shells k).g_bg (shells k).g_target (shells k).G_leak v a -
         m100_hostStarDtN (shells k).g_bg v a)
/-- Recursive `K`-layer concentric transmission-line `ABCD` Russian-doll cascade. -/
def m100_russianDollAbcd (M_def : Nat → m100_ABCDMatrix F) : Nat → m100_ABCDMatrix F
  | 0 => m100_abcdId
  | k + 1 =>
      let Mk := M_def k
      let Ck := m100_abcdPi ((1 - Mk.A) / Mk.B) (-Mk.B) ((1 - Mk.D) / Mk.B)
      m100_abcdMul (m100_russianDollAbcd M_def k) (m100_abcdMul Mk Ck)
/-- **Flagship Theorem 11 (`invented_m100_arbitrary_depth_nested_russian_doll_cloaked_topologies`)**: By induction over `K : Nat` nested cloaked shells, arbitrary `K`-layer Russian-doll topologies preserve exact outer boundary `DtN` invariance `Λ_K = Λ₀` and `ABCD_K = [[1, 0], [0, 1]]`! -/
theorem invented_m100_arbitrary_depth_nested_russian_doll_cloaked_topologies {B : Nat} (K : Nat) (Lambda0 : (Fin B → F) → (Fin B → F))
    (shells : Nat → m100_NestedCalderonShell F B)
    (h_shells_valid : ∀ k : Nat, finSum B (shells k).g_bg ≠ 0 ∧ (shells k).G_leak + finSum B (shells k).g_target ≠ 0)
    (M_def : Nat → m100_ABCDMatrix F)
    (h_wave_valid : ∀ k : Nat, (M_def k).A * (M_def k).D - (M_def k).B * (M_def k).C = 1 ∧ (M_def k).B ≠ 0)
    (Z0 : F) (hZ0 : Z0 ≠ 0) :
    (∀ (v : Fin B → F) (a : Fin B),
      m100_russianDollDtN Lambda0 shells K v a = m100_russianDollDtN Lambda0 shells 0 v a) ∧
    (∀ v : Fin B → F, dot v (m100_russianDollDtN Lambda0 shells K v) = dot v (Lambda0 v)) ∧
    m100_russianDollAbcd M_def K = m100_abcdId ∧
    m100_abcdS11 (m100_russianDollAbcd M_def K) Z0 = 0 ∧
    m100_abcdS21 (m100_russianDollAbcd M_def K) Z0 = 1 := by
  have hdtn_K : ∀ (n : Nat) (v : Fin B → F) (a : Fin B), m100_russianDollDtN Lambda0 shells n v a = Lambda0 v a := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro v a; unfold m100_russianDollDtN
      have hk := h_shells_valid k
      have hclk := (invented_m100_multiport_active_nonfoster_schur_cloak_exact_zero_scattering
        (shells k).g_bg (shells k).g_target (shells k).G_leak hk.1 hk.2).1 v a
      rw [ih v a, hclk, sub_self, add_zero]
  have habcd_K : ∀ n : Nat, m100_russianDollAbcd M_def n = m100_abcdId := by
    intro n; induction n with
    | zero => rfl
    | succ k ih =>
      unfold m100_russianDollAbcd; dsimp
      have hw := h_wave_valid k
      have hlayer := (invented_m100_transmission_line_abcd_identity_cloak_zero_phase_zero_reflection
        Z0 0 hZ0).2.2.2 (M_def k) hw.1 hw.2
      rw [ih, hlayer.1]
      show ({ A := (1 : F) * 1 + (0 : F) * 0, B := (1 : F) * 0 + (0 : F) * 1,
              C := (0 : F) * 1 + (1 : F) * 0, D := (0 : F) * 0 + (1 : F) * 1 } : m100_ABCDMatrix F) =
           { A := 1, B := 0, C := 0, D := 1 }
      have iA : (1 : F) * 1 + (0 : F) * 0 = 1 := by rw [mul_one, mul_zero, add_zero]
      have iB : (1 : F) * 0 + (0 : F) * 1 = 0 := by rw [mul_zero, zero_mul, add_zero]
      have iC : (0 : F) * 1 + (1 : F) * 0 = 0 := by rw [zero_mul, mul_zero, add_zero]
      have iD : (0 : F) * 0 + (1 : F) * 1 = 1 := by rw [mul_zero, mul_one, zero_add]
      rw [iA, iB, iC, iD]
  have hsc := m100_abcd_id_zero_reflection_unit_transmission Z0 0 hZ0
  refine ⟨fun v a => hdtn_K K v a, ?_, habcd_K K, ?_, ?_⟩
  · intro v; exact finSum_congr (fun a => congrArg (fun z => v a * z) (hdtn_K K v a))
  · rw [habcd_K K]; exact hsc.1
  · rw [habcd_K K]; exact hsc.2.1

/-! ### Section 100.11: Concrete 4-Port Rational Calderón Cloak & Asymmetric Wheatstone Cage Witness -/
/-- Uniform `4`-port unit host star background `g_host = (1, 1, 1, 1)`. -/
def m100_fourPortHostG : Fin 4 → F := fun _ => 1
/-- Conductive `4`-port target interior `g'_target = (2, 2, 2, 2)` (with `G_target = 2`). -/
def m100_fourPortTargetG : Fin 4 → F := fun _ => 2
/-- Concrete asymmetric positive-resistor Wheatstone invisibility cage `(G₁ = 2, G₂ = 4, G₃ = 3, G₄ = 6)`. -/
def m100_asymmetricWheatstoneWitness : m100_WheatstoneCloakCage F :=
  { G1 := 2, G2 := 4, G3 := 3, G4 := 3 + 3 }
/-- **Flagship Theorem 12 (`invented_m100_concrete_four_port_calderon_cloak_and_wheatstone_cage_witness`)**: Concrete `4`-port rational Calderón cloak (`g_host = 1`, `g'_target = 2`, `G_target = 2`, active NIC shunts `-4/10 < 0` and ring `1/4 - 4/10 < 0` giving `Λ_cloaked v = Λ_host v` for ALL `v ∈ F⁴`) and `100%` passive asymmetric Wheatstone cage (`G = (2, 4, 3, 6)`, `G_AB = 10 / 3`)! -/
theorem invented_m100_concrete_four_port_calderon_cloak_and_wheatstone_cage_witness :
    let ten : F := 2 + (4 + 4)
    (finSum 4 (m100_fourPortHostG (F := F)) = 4 ∧
     (2 : F) + finSum 4 (m100_fourPortTargetG (F := F)) = ten) ∧
    (∀ a : Fin 4,
      m100_calderonCloakShunt (m100_fourPortTargetG (F := F)) 2 a = -(4 / ten) ∧
      m100_calderonCloakShunt (m100_fourPortTargetG (F := F)) 2 a < 0) ∧
    (∀ a b : Fin 4,
      m100_calderonCloakRing (m100_fourPortHostG (F := F)) (m100_fourPortTargetG (F := F)) 2 a b =
        (1 : F) / 4 - 4 / ten ∧
      m100_calderonCloakRing (m100_fourPortHostG (F := F)) (m100_fourPortTargetG (F := F)) 2 a b < 0) ∧
    (∀ (v : Fin 4 → F) (a : Fin 4),
      m100_cloakedTargetDtN (m100_fourPortHostG (F := F)) (m100_fourPortTargetG (F := F)) 2 v a =
        m100_hostStarDtN (m100_fourPortHostG (F := F)) v a) ∧
    (m100_IsBalancedPositiveCage (m100_asymmetricWheatstoneWitness (F := F)) ∧
     (m100_asymmetricWheatstoneWitness (F := F)).G1 ≠ (m100_asymmetricWheatstoneWitness (F := F)).G3 ∧
     m100_cageTerminalConductance (m100_asymmetricWheatstoneWitness (F := F)) = ten / 3 ∧
     ∀ (i_H : F → F), i_H 0 = 0 → ∀ vA vB : F,
       let vc := m100_cageNodePotential (m100_asymmetricWheatstoneWitness (F := F)) vA vB
       i_H (vc - vc) = 0 ∧
       m100_cageTerminalCurrent (m100_asymmetricWheatstoneWitness (F := F)) vA vc vc = (ten / 3) * (vA - vB)) := by
  dsimp
  let ten : F := 2 + (4 + 4)
  have hsum_host : finSum 4 (m100_fourPortHostG (F := F)) = 4 := by
    show ((((0 : F) + 1) + 1) + 1) + 1 = ((1 : F) + 1) + (1 + 1)
    rw [zero_add, add_assoc ((1 : F) + 1) 1 1]
  have hsum_target : (2 : F) + finSum 4 (m100_fourPortTargetG (F := F)) = ten := by
    show (2 : F) + (((((0 : F) + 2) + 2) + 2) + 2) = 2 + (4 + 4)
    have h22 : (2 : F) + 2 = 4 := rfl
    rw [zero_add, h22, add_assoc (4 : F) 2 2, h22]
  have hten_pos : (0 : F) < ten := add_pos two_pos (add_pos four_pos four_pos)
  have hten_ne : ten ≠ 0 := ne_of_gt hten_pos
  have h22_eq4 : (2 : F) * 2 = 4 := by show (2 : F) * (1 + 1) = (1 + 1) + (1 + 1); rw [mul_add, mul_one]; rfl
  have hclk_main := invented_m100_multiport_active_nonfoster_schur_cloak_exact_zero_scattering
    (m100_fourPortHostG (F := F)) (m100_fourPortTargetG (F := F)) 2
    (by rw [hsum_host]; exact four_ne_zero) (by rw [hsum_target]; exact hten_ne)
  have hshunt : ∀ a : Fin 4,
      m100_calderonCloakShunt (m100_fourPortTargetG (F := F)) 2 a = -(4 / ten) ∧
      m100_calderonCloakShunt (m100_fourPortTargetG (F := F)) 2 a < 0 := by
    intro a; refine ⟨?_, ?_⟩
    · unfold m100_calderonCloakShunt; rw [hsum_target]; unfold m100_fourPortTargetG; rw [h22_eq4]
    · apply hclk_main.2.2 a two_pos two_pos; rw [hsum_target]; exact hten_pos
  have hring : ∀ a b : Fin 4,
      m100_calderonCloakRing (m100_fourPortHostG (F := F)) (m100_fourPortTargetG (F := F)) 2 a b = (1 : F) / 4 - 4 / ten ∧
      m100_calderonCloakRing (m100_fourPortHostG (F := F)) (m100_fourPortTargetG (F := F)) 2 a b < 0 := by
    intro a b
    have heq : m100_calderonCloakRing (m100_fourPortHostG (F := F)) (m100_fourPortTargetG (F := F)) 2 a b =
        (1 : F) / 4 - 4 / ten := by
      unfold m100_calderonCloakRing; rw [hsum_host, hsum_target]
      unfold m100_fourPortHostG m100_fourPortTargetG; rw [mul_one, h22_eq4]
    refine ⟨heq, ?_⟩; rw [heq]
    have hten_lt_16 : ten < (4 : F) * 4 := by
      have h16_eq : (4 : F) * 4 = ((2 : F) + 4) + ten := by
        unfold ten
        have h44 : (4 : F) * 4 = (4 + 4) + (4 + 4) := by
          show (4 : F) * ((1 + 1) + (1 + 1)) = _; rw [mul_add, mul_add, mul_one]
        have hr : ((2 : F) + 4) + (2 + (4 + 4)) = ((4 : F) + 4) + (4 + 4) := by
          rw [← add_assoc ((2 : F) + 4) 2 (4 + 4), add_comm (2 : F) 4, add_assoc (4 : F) 2 2]; rfl
        rw [h44, hr]
      apply lt_of_sub_pos; rw [h16_eq, add_sub_cancel]; exact add_pos (two_pos (F := F)) (four_pos (F := F))
    have h1 : ((1 : F) / 4) * ((4 : F) * ten) < (4 / ten) * ((4 : F) * ten) := by
      have hl : ((1 : F) / 4) * ((4 : F) * ten) = ten := by rw [← mul_assoc, div_mul_cancel _ four_ne_zero, one_mul]
      have hr : (4 / ten) * ((4 : F) * ten) = (4 : F) * 4 := by rw [mul_comm (4 : F) ten, ← mul_assoc, div_mul_cancel _ hten_ne]
      rw [hl, hr]; exact hten_lt_16
    have hpos_4ten : (0 : F) < (4 : F) * ten := OrderedField.mul_pos four_pos hten_pos
    have hlt_frac : (1 : F) / 4 < 4 / ten := by
      have h2 := mul_lt_mul_of_pos_right h1 (inv_pos hpos_4ten)
      rw [mul_assoc ((1 : F) / 4), mul_assoc (4 / ten), mul_inv_cancel (ne_of_gt hpos_4ten), mul_one, mul_one] at h2
      exact h2
    have hsub := OrderedField.add_lt_add_left hlt_frac (-(4 / ten))
    rw [neg_add_cancel, add_comm (-(4 / ten)), ← sub_eq_add_neg] at hsub; exact hsub
  have hcage_bal : m100_IsBalancedPositiveCage (m100_asymmetricWheatstoneWitness (F := F)) := by
    unfold m100_IsBalancedPositiveCage m100_asymmetricWheatstoneWitness; dsimp
    refine ⟨two_pos, four_pos, three_pos, add_pos three_pos three_pos, ?_⟩
    show (2 : F) * (3 + 3) = ((2 : F) + 2) * 3; rw [mul_add, add_mul, mul_comm (2 : F) 3]
  have hasym : (m100_asymmetricWheatstoneWitness (F := F)).G1 ≠ (m100_asymmetricWheatstoneWitness (F := F)).G3 := by
    unfold m100_asymmetricWheatstoneWitness; dsimp; intro heq
    have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
    have hlt : (2 : F) < 3 := by
      show (2 : F) < 2 + 1
      have h := OrderedField.add_lt_add_left h01 2; rw [add_zero] at h; exact h
    rw [heq] at hlt; exact OrderedField.lt_irrefl (3 : F) hlt
  have hcage_cond : m100_cageTerminalConductance (m100_asymmetricWheatstoneWitness (F := F)) = ten / 3 := by
    unfold m100_cageTerminalConductance m100_asymmetricWheatstoneWitness ten; dsimp
    have h3_ne : (3 : F) ≠ 0 := ne_of_gt three_pos
    have h6 : (2 : F) + 4 = 3 + 3 := by
      show (2 : F) + (2 + 2) = (2 + 1) + (2 + 1)
      have hswap : ((2 : F) + 2) + 1 = (2 + 1) + 2 :=
        (add_assoc (2 : F) 2 1).trans
          ((congrArg (fun z => (2 : F) + z) (add_comm (2 : F) 1)).trans (add_assoc (2 : F) 1 2).symm)
      calc (2 : F) + (2 + 2)
        _ = ((2 : F) + 2) + (1 + 1) := (add_assoc (2 : F) 2 2).symm
        _ = (((2 : F) + 2) + 1) + 1 := (add_assoc ((2 : F) + 2) 1 1).symm
        _ = (((2 : F) + 1) + 2) + 1 := by rw [hswap]
        _ = (2 + 1) + (2 + 1) := add_assoc ((2 : F) + 1) 2 1
    have hupper : ((2 : F) * 4) / (2 + 4) = 4 / 3 := by
      have hden : (2 : F) + 4 = 3 * 2 := by rw [h6]; show (3 : F) + 3 = 3 * (1 + 1); rw [mul_add, mul_one]
      have h26_ne : (2 : F) + 4 ≠ 0 := ne_of_gt (add_pos two_pos four_pos)
      apply eq_of_mul_right_cancel h3_ne; apply eq_of_mul_right_cancel h26_ne
      rw [mul_assoc (((2 : F) * 4) / (2 + 4)), mul_comm (3 : F) (2 + 4),
          ← mul_assoc (((2 : F) * 4) / (2 + 4)), div_mul_cancel _ h26_ne,
          div_mul_cancel _ h3_ne, mul_comm (2 : F) 4, hden, mul_assoc (4 : F) 2 3, mul_comm (2 : F) 3]
    have hlower : ((3 : F) * (3 + 3)) / (3 + (3 + 3)) = (2 + 4) / 3 := by
      have hden9 : (3 : F) + (3 + 3) = 3 * 3 := by
        show (3 : F) + (3 + 3) = 3 * ((1 + 1) + 1); rw [mul_add, mul_add, mul_one, add_comm (3 + 3) 3]
      have h9_ne : (3 : F) + (3 + 3) ≠ 0 := ne_of_gt (add_pos three_pos (add_pos three_pos three_pos))
      apply eq_of_mul_right_cancel h3_ne; apply eq_of_mul_right_cancel h9_ne
      rw [mul_assoc (((3 : F) * (3 + 3)) / (3 + (3 + 3))), mul_comm (3 : F) (3 + (3 + 3)),
          ← mul_assoc (((3 : F) * (3 + 3)) / (3 + (3 + 3))), div_mul_cancel _ h9_ne,
          div_mul_cancel _ h3_ne, hden9, ← mul_assoc (2 + 4 : F) 3 3, h6, mul_comm (3 : F) (3 + 3)]
    rw [hupper, hlower, m100_div_add_div_same, ← add_assoc (4 : F) 2 4, add_comm (4 : F) 2, add_assoc]
  refine ⟨⟨hsum_host, hsum_target⟩, hshunt, hring, hclk_main.1, ⟨hcage_bal, hasym, hcage_cond, ?_⟩⟩
  intro i_H hz vA vB
  have hcage := invented_m100_passive_positive_resistor_equipotential_cage_arbitrary_subnetwork_cloak
    (m100_asymmetricWheatstoneWitness (F := F)) hcage_bal i_H i_H hz hz vA vB
  refine ⟨hcage.2.2.2.1.1, ?_⟩
  rw [hcage.2.2.2.2.1, hcage_cond]


/-! ### Wave 2/3 Slice 05 Zero-Axiom Kron Clique-to-Star Compression (Pure Nat Induction, Zero `omega`) -/

private theorem w2s05_nat_mul_lt_mul_of_pos_left : ∀ (a b c : Nat), 0 < a → b < c → a * b < a * c
  | 0, _, _, h, _ => nomatch h
  | 1, b, c, _, hbc => by
      rw [Nat.one_mul, Nat.one_mul]; exact hbc
  | a + 2, b, c, _, hbc => by
      have ih := w2s05_nat_mul_lt_mul_of_pos_left (a + 1) b c (Nat.succ_pos a) hbc
      rw [Nat.succ_mul (a + 1) b, Nat.succ_mul (a + 1) c]
      exact Nat.add_lt_add ih hbc

/-- **New Lemma (`m100_kron_clique_to_star_bom_compression_ratio`)**:
    For every `k : Nat`, `2 * (k + 4) < (k + 4) * (k + 3)`.
    Proved by pure `Nat` structural induction (**zero `omega`**, **zero axioms**). -/
theorem m100_kron_clique_to_star_bom_compression_ratio :
    ∀ k : Nat, 2 * (k + 4) < (k + 4) * (k + 3) := by
  intro k
  have h2 : 2 < k + 3 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ k))
  have h4 : 0 < k + 4 := Nat.succ_pos (k + 3)
  rw [Nat.mul_comm 2 (k + 4)]
  exact w2s05_nat_mul_lt_mul_of_pos_left (k + 4) 2 (k + 3) h4 h2

#print axioms m100_kron_clique_to_star_bom_compression_ratio

end ElectricalCloakingCalderonDirichletToNeumannInvisibilityTopologyModule
