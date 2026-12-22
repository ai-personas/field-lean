/-! ## Module 102: 2D Topological Chern Gyrator-Capacitor Plaquette Lattices (Unidirectional Chiral Corner-Bypass Edge Routing!) & Non-Hermitian Topological Signal Funnels -/

section NonHermitianTopologicalChernHofstadterAndSkinFunnelCircuitLatticesModule

variable {F : Type u} [OrderedField F]

/-! ### Part 1: Algebraic, Order, & Finite-Sum Primitives for Non-Reciprocal & Non-Hermitian Lattices -/

/-- Left and right doubling identities `2 * x = x + x` and `x * 2 = x + x` over any `OrderedField F`. -/
private theorem m102_two_mul_laws (x : F) : (2 : F) * x = x + x ∧ x * (2 : F) = x + x := by
  have hL : (2 : F) * x = x + x := by
    show (1 + 1) * x = x + x; rw [add_mul, one_mul]
  refine ⟨hL, ?_⟩
  rw [mul_comm, hL]
/-- Characteristic-zero skew cancellation: `x = -x → x = 0` over any `OrderedField F`. -/
private theorem m102_eq_zero_of_eq_neg_self {x : F} (h : x = -x) : x = 0 := by
  apply eq_of_mul_right_cancel two_ne_zero
  have h_sum : x + x = 0 := (congrArg (fun z => x + z) h).trans (add_neg_cancel x)
  rw [(m102_two_mul_laws x).2, h_sum, zero_mul]
/-- Right-distributivity of scalar multiplication across `finSum`. -/
private theorem m102_finSum_mul_right : ∀ (n : Nat) (f : Fin n → F) (c : F),
    finSum n f * c = finSum n (fun i => f i * c)
  | 0, _, c => zero_mul c
  | n + 1, f, c => by
    show (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) * c =
         finSum n (fun i => f (castSuccFin i) * c) + f (lastFin n) * c
    rw [add_mul, m102_finSum_mul_right n]
/-- Non-negative left and right multiplication preserve `≤` over `OrderedField F`. -/
theorem m102_mul_le_mul_of_nonneg {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b ∧ a * c ≤ b * c := by
  have hL : c * a ≤ c * b := by
    apply hyst_sub_nonneg_iff.mp
    rw [← mul_sub]
    exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)
  refine ⟨hL, ?_⟩
  rw [mul_comm a c, mul_comm b c]
  exact hL
/-- Inductive natural-number power `r^d` over `OrderedField F`. -/
def m102_powF (r : F) : Nat → F
  | 0 => 1
  | d + 1 => r * m102_powF r d
/-- Exponential law `r^(a + b) = r^a * r^b` over `OrderedField F`. -/
theorem m102_powF_add (r : F) : ∀ (a b : Nat), m102_powF r (a + b) = m102_powF r a * m102_powF r b
  | 0, b => by
    rw [Nat.zero_add]
    exact (one_mul (m102_powF r b)).symm
  | a + 1, b => by
    rw [Nat.succ_add]
    show r * m102_powF r (a + b) = (r * m102_powF r a) * m102_powF r b; rw [m102_powF_add r a b, mul_assoc]

/-! ### Part 2: Time-Reversal Reciprocity No-Go vs. Skew-Symmetric 2D Hofstadter-Chern Gyrator Lattices -/

/-- Reciprocal (time-reversal symmetric) `N × N` admittance/coupling matrix: `Y i j = Y j i`. -/
def m102_isSymmetricMatrix {N : Nat} (Y : Fin N → Fin N → F) : Prop := ∀ i j : Fin N, Y i j = Y j i
/-- Skew-symmetric (lossless non-reciprocal gyrator) `N × N` coupling matrix: `G i j = -(G j i)`. -/
def m102_isSkewSymmetricMatrix {N : Nat} (G : Fin N → Fin N → F) : Prop := ∀ i j : Fin N, G i j = -(G j i)
/-- General `N`-node bilinear admittance form `vA^T M vB = ∑_i vA_i (∑_j M_{ij} vB_j)`. -/
def m102_quadBilinearForm {N : Nat} (M : Fin N → Fin N → F) (vA vB : Fin N → F) : F :=
  finSum N (fun i => vA i * finSum N (fun j => M i j * vB j))
/-- Skew-symmetric two-state chiral circulation functional `vA^T M vB - vB^T M vA`. -/
def m102_chiralCirculationForm {N : Nat} (M : Fin N → Fin N → F) (vA vB : Fin N → F) : F :=
  m102_quadBilinearForm M vA vB - m102_quadBilinearForm M vB vA
/-- Clockwise cyclic 4-node plaquette transfer sum `M_{01} + M_{12} + M_{23} + M_{30}`. -/
def m102_plaquetteCWTransfer (M : Fin 4 → Fin 4 → F) : F :=
  M ⟨0, by decide⟩ ⟨1, by decide⟩ + M ⟨1, by decide⟩ ⟨2, by decide⟩ +
  M ⟨2, by decide⟩ ⟨3, by decide⟩ + M ⟨3, by decide⟩ ⟨0, by decide⟩
/-- Counter-clockwise cyclic 4-node plaquette transfer sum `M_{10} + M_{21} + M_{32} + M_{03}`. -/
def m102_plaquetteCCWTransfer (M : Fin 4 → Fin 4 → F) : F :=
  M ⟨1, by decide⟩ ⟨0, by decide⟩ + M ⟨2, by decide⟩ ⟨1, by decide⟩ +
  M ⟨3, by decide⟩ ⟨2, by decide⟩ + M ⟨0, by decide⟩ ⟨3, by decide⟩
/-- Fubini transpose swap for `m102_quadBilinearForm`: `vB^T M vA = ∑_i vA_i (∑_j M_{ji} vB_j)`. -/
theorem m102_quadBilinearForm_transpose_swap {N : Nat} (M : Fin N → Fin N → F) (vA vB : Fin N → F) :
    m102_quadBilinearForm M vB vA =
      finSum N (fun i => vA i * finSum N (fun j => M j i * vB j)) := by
  unfold m102_quadBilinearForm
  calc finSum N (fun j => vB j * finSum N (fun i => M j i * vA i))
    _ = finSum N (fun j => finSum N (fun i => vB j * (M j i * vA i))) :=
        finSum_congr (fun j => mul_finSum N (vB j) _)
    _ = finSum N (fun i => finSum N (fun j => vB j * (M j i * vA i))) := finSum_comm N N _
    _ = finSum N (fun i => finSum N (fun j => vA i * (M j i * vB j))) := by
        apply finSum_congr; intro i
        apply finSum_congr; intro j
        calc vB j * (M j i * vA i)
          _ = (vB j * M j i) * vA i := (mul_assoc (vB j) (M j i) (vA i)).symm
          _ = vA i * (vB j * M j i) := mul_comm _ (vA i)
          _ = vA i * (M j i * vB j) := by rw [mul_comm (vB j) (M j i)]
    _ = finSum N (fun i => vA i * finSum N (fun j => M j i * vB j)) :=
        finSum_congr (fun i => (mul_finSum N (vA i) _).symm)
/-- Symmetry of the bilinear form `vA^T Y vB = vB^T Y vA` for any reciprocal matrix `Y_{ij} = Y_{ji}`. -/
theorem m102_symmetric_quadBilinearForm_comm {N : Nat}
    {Y : Fin N → Fin N → F} (h_sym : m102_isSymmetricMatrix Y) (vA vB : Fin N → F) :
    m102_quadBilinearForm Y vA vB = m102_quadBilinearForm Y vB vA := by
  calc m102_quadBilinearForm Y vA vB
    _ = finSum N (fun i => vA i * finSum N (fun j => Y j i * vB j)) := by
        unfold m102_quadBilinearForm
        exact finSum_congr (fun i => congrArg (fun s => vA i * s)
          (finSum_congr (fun j => by rw [h_sym i j])))
    _ = m102_quadBilinearForm Y vB vA := (m102_quadBilinearForm_transpose_swap Y vA vB).symm
/-- Any reciprocal 4-node plaquette (`Y_{ij} = Y_{ji}`) has identical clockwise and counter-clockwise loop transfer. -/
theorem m102_reciprocal_plaquette_cw_eq_ccw {Y4 : Fin 4 → Fin 4 → F} (h_sym : m102_isSymmetricMatrix Y4) :
    m102_plaquetteCWTransfer Y4 = m102_plaquetteCCWTransfer Y4 := by
  unfold m102_plaquetteCWTransfer m102_plaquetteCCWTransfer
  rw [h_sym ⟨0, by decide⟩ ⟨1, by decide⟩, h_sym ⟨1, by decide⟩ ⟨2, by decide⟩,
      h_sym ⟨2, by decide⟩ ⟨3, by decide⟩, h_sym ⟨3, by decide⟩ ⟨0, by decide⟩]

/-- **Flagship Theorem 1 (`invented_m102_reciprocal_2d_capacitor_grid_time_reversal_no_chiral_circulation_nogo`)**: Time-Reversal Reciprocity No-Go Theorem for 2D Capacitor / Passive Admittance Grids: Any purely
    reciprocal symmetric 2D admittance matrix (`Y_{ij} = Y_{ji}`) has identically zero skew-symmetric chiral circulation (`v_A^T Y v_B - v_B^T Y v_A = 0`) for all voltage fields `v_A, v_B`, symmetric cross-transfer
    `v_A^T Y v_B = v_B^T Y v_A`, and equal clockwise vs. counter-clockwise plaquette propagation (`CW - CCW = 0`, no unidirectional chiral edge states without time-reversal breaking). -/
theorem invented_m102_reciprocal_2d_capacitor_grid_time_reversal_no_chiral_circulation_nogo
    {N : Nat} {Y : Fin N → Fin N → F} (h_sym : m102_isSymmetricMatrix Y)
    {Y4 : Fin 4 → Fin 4 → F} (h_sym4 : m102_isSymmetricMatrix Y4) :
    (∀ vA vB : Fin N → F, m102_chiralCirculationForm Y vA vB = 0) ∧
    (∀ vA vB : Fin N → F, m102_quadBilinearForm Y vA vB = m102_quadBilinearForm Y vB vA) ∧
    (m102_plaquetteCWTransfer Y4 = m102_plaquetteCCWTransfer Y4 ∧
     m102_plaquetteCWTransfer Y4 - m102_plaquetteCCWTransfer Y4 = 0) := by
  refine ⟨?_, m102_symmetric_quadBilinearForm_comm h_sym, ?_⟩
  · intro vA vB; unfold m102_chiralCirculationForm
    rw [m102_symmetric_quadBilinearForm_comm h_sym vA vB, sub_self]
  · have h_eq := m102_reciprocal_plaquette_cw_eq_ccw h_sym4
    refine ⟨h_eq, ?_⟩
    rw [h_eq, sub_self]
/-- Tellegen ideal 2-port gyrator port-1 current `i_1 = g * v_2`. -/
def m102_gyrator2PortCurrent1 (g _v1 v2 : F) : F := g * v2
/-- Tellegen ideal 2-port gyrator port-2 current `i_2 = -(g * v_1)`. -/
def m102_gyrator2PortCurrent2 (g v1 _v2 : F) : F := -(g * v1)
/-- General antisymmetrized Hofstadter-Chern gyrator lattice matrix `G_{ij} = W_{ij} - W_{ji}` generated by any 2D `N_x × N_y` directed synthetic-flux coupling table `W`. -/
def m102_antisymmetrizeCoupling {N : Nat} (W : Fin N → Fin N → F) (i j : Fin N) : F := W i j - W j i
/-- Directed clockwise 4-node square Chern plaquette weights (`0 → 1 → 2 → 3 → 0` with strength `g`). -/
def m102_plaquette4DirectedWeight (g : F) (i j : Fin 4) : F :=
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) ∨
     (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 0) then g else 0
/-- Elementary 4-node 2D Chern plaquette skew-symmetric gyrator coupling matrix `G_plaq(g)`. -/
def m102_plaquette4GyratorMatrix (g : F) (i j : Fin 4) : F :=
  m102_antisymmetrizeCoupling (m102_plaquette4DirectedWeight g) i j
/-- Every ideal 2-port Tellegen gyrator absorbs zero instantaneous power (`v_1 i_1 + v_2 i_2 = 0`) while strictly breaking reciprocity (`g ≠ -g`) whenever `g ≠ 0`. -/
theorem m102_gyrator2Port_lossless_and_nonreciprocal (g v1 v2 : F) :
    v1 * m102_gyrator2PortCurrent1 g v1 v2 + v2 * m102_gyrator2PortCurrent2 g v1 v2 = 0 ∧
    (g ≠ 0 → g ≠ -g) := by
  refine ⟨?_, fun hg heq => hg (m102_eq_zero_of_eq_neg_self heq)⟩
  unfold m102_gyrator2PortCurrent1 m102_gyrator2PortCurrent2
  have h_comm : v2 * (g * v1) = v1 * (g * v2) := by
    calc v2 * (g * v1)
      _ = (v2 * g) * v1 := (mul_assoc v2 g v1).symm
      _ = v1 * (v2 * g) := mul_comm (v2 * g) v1
      _ = v1 * (g * v2) := by rw [mul_comm v2 g]
  rw [mul_neg, h_comm, add_neg_cancel]
/-- Any antisymmetrized 2D lattice coupling `G_{ij} = W_{ij} - W_{ji}` is strictly skew-symmetric with vanishing diagonal self-couplings `G_{ii} = 0`. -/
theorem m102_antisymmetrizeCoupling_isSkew {N : Nat} (W : Fin N → Fin N → F) :
    m102_isSkewSymmetricMatrix (m102_antisymmetrizeCoupling W) ∧
    (∀ i : Fin N, m102_antisymmetrizeCoupling W i i = 0) :=
  ⟨fun i j => (neg_sub (W j i) (W i j)).symm, fun i => sub_self (W i i)⟩
/-- **Universal Skew-Symmetric Losslessness Lemma**: For ANY `N`-node skew-symmetric coupling matrix `G_skew` (`G_{ij} = -G_{ji}`) and EVERY voltage field `v : Fin N → F`, total instantaneous power `v^T G_skew v = 0`
    identically. -/
theorem m102_skew_quadBilinearForm_self_zero {N : Nat}
    {G_skew : Fin N → Fin N → F} (h_skew : m102_isSkewSymmetricMatrix G_skew) (v : Fin N → F) :
    finSum N (fun i => v i * finSum N (fun j => G_skew i j * v j)) = 0 := by
  apply m102_eq_zero_of_eq_neg_self
  have h_swap := m102_quadBilinearForm_transpose_swap G_skew v v
  unfold m102_quadBilinearForm at h_swap
  calc finSum N (fun i => v i * finSum N (fun j => G_skew i j * v j))
    _ = finSum N (fun i => v i * finSum N (fun j => G_skew j i * v j)) := h_swap
    _ = finSum N (fun i => v i * finSum N (fun j => -(G_skew i j * v j))) :=
        finSum_congr (fun i => congrArg (fun s => v i * s)
          (finSum_congr (fun j => by rw [h_skew j i, neg_mul])))
    _ = finSum N (fun i => -(v i * finSum N (fun j => G_skew i j * v j))) :=
        finSum_congr (fun i => by rw [finSum_neg, mul_neg])
    _ = -(finSum N (fun i => v i * finSum N (fun j => G_skew i j * v j))) := finSum_neg N _
/-- The 4-node Chern plaquette gyrator matrix `m102_plaquette4GyratorMatrix g` breaks reciprocity (`G_{01} = g ≠ -g = G_{10}` for `g ≠ 0`) and threads non-zero clockwise synthetic magnetic flux. -/
theorem m102_plaquette4GyratorMatrix_flux_and_nonreciprocity (g : F) :
    m102_isSkewSymmetricMatrix (m102_plaquette4GyratorMatrix g) ∧
    m102_plaquette4GyratorMatrix g ⟨0, by decide⟩ ⟨1, by decide⟩ = g ∧
    m102_plaquette4GyratorMatrix g ⟨1, by decide⟩ ⟨0, by decide⟩ = -g ∧
    (g ≠ 0 →
      m102_plaquette4GyratorMatrix g ⟨0, by decide⟩ ⟨1, by decide⟩ ≠
      m102_plaquette4GyratorMatrix g ⟨1, by decide⟩ ⟨0, by decide⟩) ∧
    m102_plaquetteCWTransfer (m102_plaquette4GyratorMatrix g) = (g + g) + (g + g) ∧
    m102_plaquetteCCWTransfer (m102_plaquette4GyratorMatrix g) = -((g + g) + (g + g)) := by
  have h_skew : m102_isSkewSymmetricMatrix (m102_plaquette4GyratorMatrix g) :=
    (m102_antisymmetrizeCoupling_isSkew (m102_plaquette4DirectedWeight g)).1
  have h01 : m102_plaquette4GyratorMatrix g ⟨0, by decide⟩ ⟨1, by decide⟩ = g := sub_zero g
  have h12 : m102_plaquette4GyratorMatrix g ⟨1, by decide⟩ ⟨2, by decide⟩ = g := sub_zero g
  have h23 : m102_plaquette4GyratorMatrix g ⟨2, by decide⟩ ⟨3, by decide⟩ = g := sub_zero g
  have h30 : m102_plaquette4GyratorMatrix g ⟨3, by decide⟩ ⟨0, by decide⟩ = g := sub_zero g
  have h10 : m102_plaquette4GyratorMatrix g ⟨1, by decide⟩ ⟨0, by decide⟩ = -g := by
    rw [h_skew ⟨1, by decide⟩ ⟨0, by decide⟩, h01]
  have h21 : m102_plaquette4GyratorMatrix g ⟨2, by decide⟩ ⟨1, by decide⟩ = -g := by
    rw [h_skew ⟨2, by decide⟩ ⟨1, by decide⟩, h12]
  have h32 : m102_plaquette4GyratorMatrix g ⟨3, by decide⟩ ⟨2, by decide⟩ = -g := by
    rw [h_skew ⟨3, by decide⟩ ⟨2, by decide⟩, h23]
  have h03 : m102_plaquette4GyratorMatrix g ⟨0, by decide⟩ ⟨3, by decide⟩ = -g := by
    rw [h_skew ⟨0, by decide⟩ ⟨3, by decide⟩, h30]
  refine ⟨h_skew, h01, h10, ?_, ?_, ?_⟩
  · intro hg heq
    rw [h01, h10] at heq
    exact hg (m102_eq_zero_of_eq_neg_self heq)
  · unfold m102_plaquetteCWTransfer
    rw [h01, h12, h23, h30, add_assoc (g + g) g g]
  · unfold m102_plaquetteCCWTransfer
    rw [h10, h21, h32, h03, add_assoc (-g + -g) (-g) (-g), ← neg_add g g, ← neg_add (g + g) (g + g)]

/-- **Flagship Theorem 2 (`invented_m102_2d_plaquette_gyrator_flux_skew_hermitian_lossless_conservation`)**: 2D Topological Chern-Hofstadter Gyrator Lattice Lossless Conservation & Time-Reversal Breaking: 1. Any `N`-node
    (`N_x × N_y` flattened) skew-symmetric gyrator coupling matrix `G_skew` (`G_skew i j = -(G_skew j i)`) exhibits **exact zero instantaneous power dissipation** `finSum N (fun i => v i * finSum N (fun j => G_skew i j *
    v j)) = 0` for EVERY voltage field `v`, 2. For `g_gyr ≠ 0`, any off-diagonal gyrator link `G_skew i j = g_gyr` strictly breaks reciprocity (`G_skew i j ≠ G_skew j i`), and 3. The concrete 4-node 2D Chern plaquette
    `m102_plaquette4GyratorMatrix g_gyr` is lossless for all `v : Fin 4 → F` while strictly breaking reciprocity (`G_{01} ≠ G_{10}`) for `g_gyr ≠ 0`. -/
theorem invented_m102_2d_plaquette_gyrator_flux_skew_hermitian_lossless_conservation
    {N : Nat} {G_skew : Fin N → Fin N → F} (h_skew : m102_isSkewSymmetricMatrix G_skew)
    (g_gyr : F) :
    (∀ v : Fin N → F,
      finSum N (fun i => v i * finSum N (fun j => G_skew i j * v j)) = 0) ∧
    (∀ i j : Fin N, G_skew i j = g_gyr → g_gyr ≠ 0 → G_skew i j ≠ G_skew j i) ∧
    (∀ v4 : Fin 4 → F,
      finSum 4 (fun i => v4 i * finSum 4 (fun j => m102_plaquette4GyratorMatrix g_gyr i j * v4 j)) = 0) ∧
    (g_gyr ≠ 0 →
      m102_plaquette4GyratorMatrix g_gyr ⟨0, by decide⟩ ⟨1, by decide⟩ ≠
      m102_plaquette4GyratorMatrix g_gyr ⟨1, by decide⟩ ⟨0, by decide⟩) := by
  have h_plaq := m102_plaquette4GyratorMatrix_flux_and_nonreciprocity g_gyr
  refine ⟨m102_skew_quadBilinearForm_self_zero h_skew, ?_,
          m102_skew_quadBilinearForm_self_zero h_plaq.1, h_plaq.2.2.2.1⟩
  intro i j hij hne heq
  have hji : G_skew j i = -g_gyr := by rw [h_skew j i, hij]
  rw [hij, hji] at heq
  exact hne (m102_eq_zero_of_eq_neg_self heq)

/-! ### Part 3: Discrete Stokes' Theorem on 2D Plaquette Grids, `L`-Corner Detour, Polarity Flip, & Domain-Wall Highways -/

/-- Net rightward (`+x`) current on horizontal lattice edge `(x, y) → (x + 1, y)` induced by an arbitrary 2D clockwise plaquette vorticity distribution `P : Nat → Nat → F`. -/
def m102_horizPlaquetteEdgeCurrent (P : Nat → Nat → F) (x y : Nat) : F := (match y with | 0 => 0 | y' + 1 => P x y') - P x y
/-- Net upward (`+y`) current on vertical lattice edge `(x, y) → (x, y + 1)` induced by an arbitrary 2D clockwise plaquette vorticity distribution `P : Nat → Nat → F`. -/
def m102_vertPlaquetteEdgeCurrent (P : Nat → Nat → F) (x y : Nat) : F := P x y - (match x with | 0 => 0 | x' + 1 => P x' y)
/-- Net 2D lattice vertex KCL divergence `(I_east - I_west) + (I_north - I_south)` at any vertex `(x, y)`. -/
def m102_lattice2DVertexDivergence (P : Nat → Nat → F) (x y : Nat) : F :=
  let iEast  := m102_horizPlaquetteEdgeCurrent P x y
  let iWest  := match x with | 0 => 0 | x' + 1 => m102_horizPlaquetteEdgeCurrent P x' y
  let iNorth := m102_vertPlaquetteEdgeCurrent P x y
  let iSouth := match y with | 0 => 0 | y' + 1 => m102_vertPlaquetteEdgeCurrent P x y'
  (iEast - iWest) + (iNorth - iSouth)
/-- Uniform `Mx × Ny` rectangular 2D Chern plaquette lattice with clockwise strength `g` on `[0, Mx) × [0, Ny)`. -/
def m102_rectPlaquetteField (Mx Ny : Nat) (g : F) (x y : Nat) : F :=
  if x < Mx ∧ y < Ny then g else 0
/-- Single-plaquette-excised 2D Chern lattice (`(x_void, y_void)` removed from `P`). -/
def m102_excisePlaquette (P : Nat → Nat → F) (x_void y_void : Nat) (x y : Nat) : F :=
  if x = x_void ∧ y = y_void then 0 else P x y
/-- 2D Chern heterojunction domain-wall plaquette field across `y = Y_wall`: `+g` (`Chern +1`) for `0 ≤ y < Y_wall` and `-g` (`Chern -1`) for `Y_wall ≤ y < Y_max` (`x < Mx`). -/
def m102_chernDomainWallField (Mx Y_wall Y_max : Nat) (g : F) (x y : Nat) : F :=
  if x < Mx then
    if y < Y_wall then g else if y < Y_max then -g else 0
  else 0
/-- **Universal 2D Plaquette Curl-Divergence Identity (`div(curl P) = 0`)**: For ANY 2D plaquette distribution `P : Nat → Nat → F`, nodal KCL vanishes at EVERY vertex `(x, y)`. -/
theorem m102_lattice2D_vertex_kcl_zero (P : Nat → Nat → F) (x y : Nat) :
    m102_lattice2DVertexDivergence P x y = 0 := by
  cases x with
  | zero =>
    cases y with
    | zero =>
      show ((0 - P 0 0) - 0) + ((P 0 0 - 0) - 0) = 0
      rw [sub_zero, sub_zero, sub_zero, sub_eq_add_neg 0 (P 0 0), zero_add, neg_add_cancel]
    | succ y' =>
      show ((P 0 y' - P 0 (y' + 1)) - 0) + ((P 0 (y' + 1) - 0) - (P 0 y' - 0)) = 0
      rw [sub_zero, sub_zero, sub_zero,
          sub_add_sub_comm (P 0 y') (P 0 (y' + 1)) (P 0 (y' + 1)) (P 0 y'),
          add_comm (P 0 (y' + 1)) (P 0 y'), sub_self]
  | succ x' =>
    cases y with
    | zero =>
      show ((0 - P (x' + 1) 0) - (0 - P x' 0)) + ((P (x' + 1) 0 - P x' 0) - 0) = 0
      rw [sub_zero ((P (x' + 1) 0 - P x' 0))]
      have h1 : (0 - P (x' + 1) 0) - (0 - P x' 0) = -(P (x' + 1) 0 - P x' 0) := by
        rw [sub_eq_add_neg 0 (P (x' + 1) 0), zero_add, sub_eq_add_neg 0 (P x' 0), zero_add,
            sub_eq_add_neg (-P (x' + 1) 0) (-P x' 0), neg_neg,
            add_comm (-P (x' + 1) 0) (P x' 0), ← sub_eq_add_neg, neg_sub]
      rw [h1, neg_add_cancel]
    | succ y' =>
      show ((P (x' + 1) y' - P (x' + 1) (y' + 1)) - (P x' y' - P x' (y' + 1))) +
           ((P (x' + 1) (y' + 1) - P x' (y' + 1)) - (P (x' + 1) y' - P x' y')) = 0
      rw [sub_add_sub_comm,
          sub_add_sub_cancel (P (x' + 1) y') (P (x' + 1) (y' + 1)) (P x' (y' + 1)),
          add_comm (P x' y' - P x' (y' + 1)) (P (x' + 1) y' - P x' y'),
          sub_add_sub_cancel (P (x' + 1) y') (P x' y') (P x' (y' + 1)), sub_self]
/-- **General `Mx × Ny` Interior Bulk Cancellation (`Discrete Stokes' Bulk Vanishing`)**: Inside any `Mx × Ny` uniform `+g` gyrator plaquette lattice, EVERY shared interior horizontal edge (`x < Mx, 0 < y < Ny`) and
    EVERY shared interior vertical edge (`0 < x < Mx, y < Ny`) carries `g - g = 0` net current. -/
theorem m102_rectPlaquette_bulk_cancellation (Mx Ny : Nat) (g : F) : (∀ x y' : Nat, x < Mx → y' + 1 < Ny →
      m102_horizPlaquetteEdgeCurrent (m102_rectPlaquetteField Mx Ny g) x (y' + 1) = 0) ∧
    (∀ x' y : Nat, x' + 1 < Mx → y < Ny →
      m102_vertPlaquetteEdgeCurrent (m102_rectPlaquetteField Mx Ny g) (x' + 1) y = 0) := by
  refine ⟨?_, ?_⟩
  · intro x y' hx hy1
    show (if x < Mx ∧ y' < Ny then g else 0) - (if x < Mx ∧ y' + 1 < Ny then g else 0) = 0
    rw [if_pos ⟨hx, le_of_succ_le hy1⟩, if_pos ⟨hx, hy1⟩, sub_self]
  · intro x' y hx1 hy
    show (if x' + 1 < Mx ∧ y < Ny then g else 0) - (if x' < Mx ∧ y < Ny then g else 0) = 0
    rw [if_pos ⟨hx1, hy⟩, if_pos ⟨le_of_succ_le hx1, hy⟩, sub_self]
/-- **General `Mx × Ny` Outer Perimeter Unidirectional Chiral Circulation**: Around the outer boundary of any `Mx × Ny` (`0 < Mx, 0 < Ny`) `+g` Chern plaquette lattice, the perimeter carries a clockwise edge current of
    magnitude `g` (`+g` Left/Top, `-g` Right/Bottom). -/
theorem m102_rectPlaquette_perimeter_chiral_circulation {Mx Ny : Nat} (hMx : 0 < Mx) (hNy : 0 < Ny) (g : F) :
    (∀ y : Nat, y < Ny →
      m102_vertPlaquetteEdgeCurrent (m102_rectPlaquetteField Mx Ny g) 0 y = g) ∧
    (∀ x : Nat, x < Mx →
      m102_horizPlaquetteEdgeCurrent (m102_rectPlaquetteField Mx Ny g) x Ny = g) ∧
    (∀ y : Nat, y < Ny →
      m102_vertPlaquetteEdgeCurrent (m102_rectPlaquetteField Mx Ny g) Mx y = -g) ∧
    (∀ x : Nat, x < Mx →
      m102_horizPlaquetteEdgeCurrent (m102_rectPlaquetteField Mx Ny g) x 0 = -g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    show (if 0 < Mx ∧ y < Ny then g else 0) - 0 = g; rw [if_pos ⟨hMx, hy⟩, sub_zero]
  · intro x hx
    cases Ny with
    | zero => exact False.elim (not_lt_self 0 hNy)
    | succ ny' =>
      show (if x < Mx ∧ ny' < ny' + 1 then g else 0) -
           (if x < Mx ∧ ny' + 1 < ny' + 1 then g else 0) = g
      rw [if_pos ⟨hx, Nat.le.refl⟩, if_neg (fun h => not_lt_self (ny' + 1) h.2), sub_zero]
  · intro y hy
    cases Mx with
    | zero => exact False.elim (not_lt_self 0 hMx)
    | succ mx' =>
      show (if mx' + 1 < mx' + 1 ∧ y < Ny then g else 0) -
           (if mx' < mx' + 1 ∧ y < Ny then g else 0) = -g
      rw [if_neg (fun h => not_lt_self (mx' + 1) h.1), if_pos ⟨Nat.le.refl, hy⟩, sub_eq_add_neg, zero_add]
  · intro x hx
    show 0 - (if x < Mx ∧ 0 < Ny then g else 0) = -g; rw [if_pos ⟨hx, hNy⟩, sub_eq_add_neg, zero_add]
/-- Concrete `2 × 2` plaquette (`9` vertices, `12` directed edges) `CircuitGraph 9 12` source map: Horizontal edges `0..5` (`+x`): `0→1, 1→2, 3→4, 4→5, 6→7, 7→8`; Vertical edges `6..11` (`+y`): `0→3, 3→6, 1→4, 4→7, 2→5,
    5→8`. -/
def m102_grid2x2Src (e : Fin 12) : Fin 9 :=
  if e.val = 0 then ⟨0, by decide⟩ else if e.val = 1 then ⟨1, by decide⟩
  else if e.val = 2 then ⟨3, by decide⟩ else if e.val = 3 then ⟨4, by decide⟩
  else if e.val = 4 then ⟨6, by decide⟩ else if e.val = 5 then ⟨7, by decide⟩
  else if e.val = 6 then ⟨0, by decide⟩ else if e.val = 7 then ⟨3, by decide⟩
  else if e.val = 8 then ⟨1, by decide⟩ else if e.val = 9 then ⟨4, by decide⟩
  else if e.val = 10 then ⟨2, by decide⟩ else ⟨5, by decide⟩
/-- Concrete `2 × 2` plaquette `CircuitGraph 9 12` destination vertex map. -/
def m102_grid2x2Dst (e : Fin 12) : Fin 9 :=
  if e.val = 0 then ⟨1, by decide⟩ else if e.val = 1 then ⟨2, by decide⟩
  else if e.val = 2 then ⟨4, by decide⟩ else if e.val = 3 then ⟨5, by decide⟩
  else if e.val = 4 then ⟨7, by decide⟩ else if e.val = 5 then ⟨8, by decide⟩
  else if e.val = 6 then ⟨3, by decide⟩ else if e.val = 7 then ⟨6, by decide⟩
  else if e.val = 8 then ⟨4, by decide⟩ else if e.val = 9 then ⟨7, by decide⟩
  else if e.val = 10 then ⟨5, by decide⟩ else ⟨8, by decide⟩
/-- Operational `CircuitGraph 9 12` of the `2 × 2` tiled Chern gyrator plaquette chip. -/
def m102_grid2x2Graph : CircuitGraph 9 12 :=
  { src := m102_grid2x2Src, dst := m102_grid2x2Dst }
/-- Superposed branch current on `CircuitGraph 9 12` generated by four clockwise square plaquettes `(gBL, gTL, gTR, gBR)`: interior shared edges are `e2, e3, e8, e9`; outer edges are `e0,e1,e10,e11,e5,e4,e7,e6`. -/
def m102_grid2x2EdgeCurrent (gBL gTL gTR gBR : F) (e : Fin 12) : F :=
  if e.val = 0 then -gBL else if e.val = 1 then -gBR
  else if e.val = 2 then gBL - gTL else if e.val = 3 then gBR - gTR
  else if e.val = 4 then gTL else if e.val = 5 then gTR
  else if e.val = 6 then gBL else if e.val = 7 then gTL
  else if e.val = 8 then gBR - gBL else if e.val = 9 then gTR - gTL
  else if e.val = 10 then -gBR else -gTR
/-- **Exact `CircuitGraph 9 12` KCL Continuity for Arbitrary 4-Plaquette Vorticities `(gBL, gTL, gTR, gBR)`**: `divergence m102_grid2x2Graph (m102_grid2x2EdgeCurrent gBL gTL gTR gBR) v = 0` at every vertex `v : Fin 9`. -/
theorem m102_grid2x2_divergence_zero (gBL gTL gTR gBR : F) (v : Fin 9) :
    divergence m102_grid2x2Graph (m102_grid2x2EdgeCurrent gBL gTL gTR gBR) v = 0 := by
  have h_not_add : ∀ (n k : Nat), ¬(n + k < k) := by
    intro n k
    induction k with
    | zero => intro h; cases h
    | succ k' ih => intro h; exact ih (pred_le_pred h)
  have h_exp : ∀ (f : Fin 12 → F), finSum 12 f =
      (((((((((((0 + f ⟨0, by decide⟩) + f ⟨1, by decide⟩) + f ⟨2, by decide⟩) +
        f ⟨3, by decide⟩) + f ⟨4, by decide⟩) + f ⟨5, by decide⟩) +
        f ⟨6, by decide⟩) + f ⟨7, by decide⟩) + f ⟨8, by decide⟩) +
        f ⟨9, by decide⟩) + f ⟨10, by decide⟩) + f ⟨11, by decide⟩ := fun _ => rfl
  unfold divergence
  rw [h_exp]
  match v with
  | ⟨0, _⟩ =>
    show (((((((((((0 + (-gBL - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (gBL - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0) = 0
    (repeat rw [sub_zero]); (repeat rw [add_zero]); rw [zero_add, neg_add_cancel]
  | ⟨1, _⟩ =>
    show (((((((((((0 + (0 - (-gBL))) + (-gBR - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + ((gBR - gBL) - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0) = 0
    (repeat rw [sub_zero]); (repeat rw [add_zero]); rw [zero_add, sub_eq_add_neg 0 (-gBL), zero_add, neg_neg,
        add_assoc gBL (-gBR) (gBR - gBL), sub_eq_add_neg gBR gBL,
        ← add_assoc (-gBR) gBR (-gBL), neg_add_cancel gBR, zero_add, add_neg_cancel]
  | ⟨2, _⟩ =>
    show (((((((((((0 + (0 - 0)) + (0 - (-gBR))) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (-gBR - 0)) + (0 - 0) = 0
    (repeat rw [sub_zero]); (repeat rw [add_zero]); rw [zero_add, sub_eq_add_neg 0 (-gBR), zero_add, neg_neg, add_neg_cancel]
  | ⟨3, _⟩ =>
    show (((((((((((0 + (0 - 0)) + (0 - 0)) + ((gBL - gTL) - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - gBL)) + (gTL - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0) = 0
    (repeat rw [sub_zero]); (repeat rw [add_zero]); rw [zero_add, sub_eq_add_neg 0 gBL, zero_add, add_comm (gBL - gTL) (-gBL),
        sub_eq_add_neg gBL gTL, ← add_assoc (-gBL) gBL (-gTL),
        neg_add_cancel gBL, zero_add, neg_add_cancel]
  | ⟨4, _⟩ =>
    show (((((((((((0 + (0 - 0)) + (0 - 0)) + (0 - (gBL - gTL))) + ((gBR - gTR) - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - (gBR - gBL))) + ((gTR - gTL) - 0)) + (0 - 0)) + (0 - 0) = 0
    (repeat rw [sub_zero]); (repeat rw [add_zero]); rw [zero_add, sub_eq_add_neg 0 (gBL - gTL), zero_add, neg_sub gBL gTL,
        sub_eq_add_neg 0 (gBR - gBL), zero_add, neg_sub gBR gBL]
    calc (((gTL - gBL) + (gBR - gTR)) + (gBL - gBR)) + (gTR - gTL)
      _ = ((gTL - gBL) + (gBL - gBR)) + ((gBR - gTR) + (gTR - gTL)) := by
          rw [add_assoc ((gTL - gBL) + (gBR - gTR)) (gBL - gBR) (gTR - gTL),
              add_add_add_comm (gTL - gBL) (gBR - gTR) (gBL - gBR) (gTR - gTL)]
      _ = (gTL - gBR) + (gBR - gTL) := by
          rw [sub_add_sub_cancel gTL gBL gBR, sub_add_sub_cancel gBR gTR gTL]
      _ = 0 := by rw [sub_add_sub_cancel gTL gBR gTL, sub_self]
  | ⟨5, _⟩ =>
    show (((((((((((0 + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - (gBR - gTR))) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - (-gBR))) + (-gTR - 0) = 0
    (repeat rw [sub_zero]); (repeat rw [add_zero]); rw [zero_add, sub_eq_add_neg 0 (gBR - gTR), zero_add, neg_sub gBR gTR,
        sub_eq_add_neg 0 (-gBR), zero_add, neg_neg, sub_add_cancel gTR gBR, add_neg_cancel]
  | ⟨6, _⟩ =>
    show (((((((((((0 + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (gTL - 0)) + (0 - 0)) + (0 - 0)) + (0 - gTL)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0) = 0
    (repeat rw [sub_zero]); (repeat rw [add_zero]); rw [zero_add, sub_eq_add_neg 0 gTL, zero_add, add_neg_cancel]
  | ⟨7, _⟩ =>
    show (((((((((((0 + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - gTL)) + (gTR - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - (gTR - gTL))) + (0 - 0)) + (0 - 0) = 0
    (repeat rw [sub_zero]); (repeat rw [add_zero]); rw [zero_add, sub_eq_add_neg 0 gTL, zero_add, sub_eq_add_neg 0 (gTR - gTL), zero_add,
        neg_sub gTR gTL, add_comm (-gTL) gTR, ← sub_eq_add_neg gTR gTL,
        sub_add_sub_cancel gTR gTL gTR, sub_self]
  | ⟨8, _⟩ =>
    show (((((((((((0 + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - gTR)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - 0)) + (0 - (-gTR)) = 0
    (repeat rw [sub_zero]); (repeat rw [add_zero]); rw [zero_add, sub_eq_add_neg 0 gTR, zero_add, sub_eq_add_neg 0 (-gTR), zero_add, neg_neg, neg_add_cancel]
  | ⟨n + 9, h⟩ => exact False.elim (h_not_add n 9 h)

/-- **Flagship Theorem 3 (`invented_m102_chiral_perimeter_circulator_lattice_bulk_cancellation_and_edge_mode`)**: Topological Bulk-Boundary Cancellation Miracle (`Discrete Stokes' Theorem for Gyrator Plaquettes`): 1. On
    ANY `Mx × Ny` (`0 < Mx, 0 < Ny`) 2D grid of clockwise `+g` gyrator plaquettes, EVERY interior shared horizontal edge and EVERY interior shared vertical edge cancels identically (`+g - g = 0`), leaving a purely
    boundary-localized clockwise chiral edge current around the outer perimeter; 2. On the operational `2 × 2` `CircuitGraph 9 12` chip `(g, g, g, g)`, all 4 interior bulk edges (`e2, e3, e8, e9`) vanish identically (`=
    0`), all 8 outer perimeter edges circulate clockwise, and `divergence m102_grid2x2Graph i v = 0` holds at all `9` vertices `v : Fin 9`. -/
theorem invented_m102_chiral_perimeter_circulator_lattice_bulk_cancellation_and_edge_mode
    {Mx Ny : Nat} (hMx : 0 < Mx) (hNy : 0 < Ny) (g : F) :
    let P_rect := m102_rectPlaquetteField Mx Ny g
    let i_2x2 := m102_grid2x2EdgeCurrent g g g g
    ((∀ x y' : Nat, x < Mx → y' + 1 < Ny → m102_horizPlaquetteEdgeCurrent P_rect x (y' + 1) = 0) ∧
     (∀ x' y : Nat, x' + 1 < Mx → y < Ny → m102_vertPlaquetteEdgeCurrent P_rect (x' + 1) y = 0)) ∧
    ((∀ y : Nat, y < Ny → m102_vertPlaquetteEdgeCurrent P_rect 0 y = g) ∧
     (∀ x : Nat, x < Mx → m102_horizPlaquetteEdgeCurrent P_rect x Ny = g) ∧
     (∀ y : Nat, y < Ny → m102_vertPlaquetteEdgeCurrent P_rect Mx y = -g) ∧
     (∀ x : Nat, x < Mx → m102_horizPlaquetteEdgeCurrent P_rect x 0 = -g)) ∧
    (i_2x2 ⟨2, by decide⟩ = 0 ∧ i_2x2 ⟨3, by decide⟩ = 0 ∧
     i_2x2 ⟨8, by decide⟩ = 0 ∧ i_2x2 ⟨9, by decide⟩ = 0) ∧
    (i_2x2 ⟨6, by decide⟩ = g ∧ i_2x2 ⟨7, by decide⟩ = g ∧
     i_2x2 ⟨4, by decide⟩ = g ∧ i_2x2 ⟨5, by decide⟩ = g ∧
     i_2x2 ⟨11, by decide⟩ = -g ∧ i_2x2 ⟨10, by decide⟩ = -g ∧
     i_2x2 ⟨1, by decide⟩ = -g ∧ i_2x2 ⟨0, by decide⟩ = -g) ∧
    (∀ v : Fin 9, divergence m102_grid2x2Graph i_2x2 v = 0) :=
  ⟨m102_rectPlaquette_bulk_cancellation Mx Ny g,
   m102_rectPlaquette_perimeter_chiral_circulation hMx hNy g,
   ⟨sub_self g, sub_self g, sub_self g, sub_self g⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   m102_grid2x2_divergence_zero g g g g⟩
/-- Removing an interior or corner plaquette `(x0 + 1, y0 + 1)` from a uniform `+g` region exposes uncanceled detour currents `±g` along the newly created defect boundary while keeping KCL = `0`. -/
theorem m102_excised_plaquette_exposed_edge_detour
    {Mx Ny x0 y0 : Nat} (hx : x0 + 1 < Mx) (hy : y0 + 1 < Ny) (g : F) :
    let P_def := m102_excisePlaquette (m102_rectPlaquetteField Mx Ny g) (x0 + 1) (y0 + 1)
    m102_vertPlaquetteEdgeCurrent P_def (x0 + 1) (y0 + 1) = -g ∧
    m102_horizPlaquetteEdgeCurrent P_def (x0 + 1) (y0 + 1) = g ∧
    (∀ x y : Nat, m102_lattice2DVertexDivergence P_def x y = 0) := by
  have hx0 : x0 < Mx := le_of_succ_le hx
  have hy0 : y0 < Ny := le_of_succ_le hy
  have h_ne_x : ¬(x0 = x0 + 1 ∧ y0 + 1 = y0 + 1) := fun h => by
    have hlt : x0 < x0 + 1 := Nat.le.refl
    rw [← h.1] at hlt
    exact not_lt_self x0 hlt
  have h_ne_y : ¬(x0 + 1 = x0 + 1 ∧ y0 = y0 + 1) := fun h => by
    have hlt : y0 < y0 + 1 := Nat.le.refl
    rw [← h.2] at hlt
    exact not_lt_self y0 hlt
  refine ⟨?_, ?_, m102_lattice2D_vertex_kcl_zero _⟩
  · show (if x0 + 1 = x0 + 1 ∧ y0 + 1 = y0 + 1 then 0 else if x0 + 1 < Mx ∧ y0 + 1 < Ny then g else 0) -
         (if x0 = x0 + 1 ∧ y0 + 1 = y0 + 1 then 0 else if x0 < Mx ∧ y0 + 1 < Ny then g else 0) = -g
    rw [if_pos ⟨rfl, rfl⟩, if_neg h_ne_x, if_pos ⟨hx0, hy⟩, sub_eq_add_neg, zero_add]
  · show (if x0 + 1 = x0 + 1 ∧ y0 = y0 + 1 then 0 else if x0 + 1 < Mx ∧ y0 < Ny then g else 0) -
         (if x0 + 1 = x0 + 1 ∧ y0 + 1 = y0 + 1 then 0 else if x0 + 1 < Mx ∧ y0 + 1 < Ny then g else 0) = g
    rw [if_neg h_ne_y, if_pos ⟨hx, hy0⟩, if_pos ⟨rfl, rfl⟩, sub_zero]

/-- **Flagship Theorem 4 (`invented_m102_chiral_edge_mode_defect_and_missing_corner_complete_immunity`)**: Topological Chiral Corner-Bypass & Missing-Corner Defect Complete Immunity: Excise the top-right corner plaquette
    (`gTR = 0`, leaving an `L`-shaped 3-plaquette chip `(g, g, 0, g)` on `CircuitGraph 9 12`, plus general `(x0+1, y0+1)` defect removal on any `Mx × Ny` grid): 1. Remaining interior shared bulk edges (`e2` and `e8`)
    STILL cancel identically (`g - g = 0`, **zero bulk leakage**!), while excised corner outer edges (`e5, e11`) carry `0` current; 2. Newly exposed `L`-notch boundary edges (`e9: 4→7` and `e3: 4→5`) retain uncanceled
    `-g` (`+g` downward `7 → 4`) and `+g` (`+g` rightward `4 → 5`), seamlessly detouring `100%` of the clockwise `+g` perimeter current around the missing corner; 3. Exact nodal KCL `divergence m102_grid2x2Graph i_L v =
    0` holds at ALL `9` vertices `v : Fin 9`! -/
theorem invented_m102_chiral_edge_mode_defect_and_missing_corner_complete_immunity
    {Mx Ny x0 y0 : Nat} (hx : x0 + 1 < Mx) (hy : y0 + 1 < Ny) (g : F) :
    let i_L := m102_grid2x2EdgeCurrent g g 0 g
    let P_def := m102_excisePlaquette (m102_rectPlaquetteField Mx Ny g) (x0 + 1) (y0 + 1)
    (i_L ⟨2, by decide⟩ = 0 ∧ i_L ⟨8, by decide⟩ = 0) ∧
    (i_L ⟨5, by decide⟩ = 0 ∧ i_L ⟨11, by decide⟩ = 0) ∧
    (i_L ⟨6, by decide⟩ = g ∧ i_L ⟨7, by decide⟩ = g ∧
     i_L ⟨4, by decide⟩ = g ∧ i_L ⟨9, by decide⟩ = -g ∧
     i_L ⟨3, by decide⟩ = g ∧ i_L ⟨10, by decide⟩ = -g ∧
     i_L ⟨1, by decide⟩ = -g ∧ i_L ⟨0, by decide⟩ = -g) ∧
    (∀ v : Fin 9, divergence m102_grid2x2Graph i_L v = 0) ∧
    (m102_vertPlaquetteEdgeCurrent P_def (x0 + 1) (y0 + 1) = -g ∧
     m102_horizPlaquetteEdgeCurrent P_def (x0 + 1) (y0 + 1) = g ∧
     (∀ x y : Nat, m102_lattice2DVertexDivergence P_def x y = 0)) := by
  have h_e9 : (0 : F) - g = -g := by rw [sub_eq_add_neg, zero_add]
  refine ⟨⟨sub_self g, sub_self g⟩, ⟨rfl, neg_zero⟩,
          ⟨rfl, rfl, rfl, h_e9, sub_zero g, rfl, rfl, rfl⟩,
          m102_grid2x2_divergence_zero g g 0 g,
          m102_excised_plaquette_exposed_edge_detour hx hy g⟩
/-- Negating an arbitrary 2D plaquette distribution `P ↦ -P` negates every horizontal and vertical lattice edge current identically across the entire 2D plane. -/
theorem m102_plaquette_field_negation_linearity (P : Nat → Nat → F) (x y : Nat) :
    m102_horizPlaquetteEdgeCurrent (fun u w => -(P u w)) x y =
      -(m102_horizPlaquetteEdgeCurrent P x y) ∧
    m102_vertPlaquetteEdgeCurrent (fun u w => -(P u w)) x y =
      -(m102_vertPlaquetteEdgeCurrent P x y) := by
  refine ⟨?_, ?_⟩
  · cases y with
    | zero =>
      show 0 - (-(P x 0)) = -(0 - P x 0)
      rw [sub_eq_add_neg 0 (-(P x 0)), zero_add, sub_eq_add_neg 0 (P x 0), zero_add]
    | succ y' =>
      show (-(P x y')) - (-(P x (y' + 1))) = -(P x y' - P x (y' + 1))
      rw [sub_eq_add_neg (-(P x y')) (-(P x (y' + 1))), neg_neg, neg_sub, sub_eq_add_neg, add_comm]
  · cases x with
    | zero =>
      show (-(P 0 y)) - 0 = -(P 0 y - 0); rw [sub_zero, sub_zero]
    | succ x' =>
      show (-(P (x' + 1) y)) - (-(P x' y)) = -(P (x' + 1) y - P x' y)
      rw [sub_eq_add_neg (-(P (x' + 1) y)) (-(P x' y)), neg_neg, neg_sub, sub_eq_add_neg, add_comm]

/-- **Flagship Theorem 5 (`invented_m102_gyrator_polarity_reversal_flips_topological_chirality`)**: Gyrator Polarity Reversal Flips Topological Chirality (`Chern +1 ↦ Chern -1`): Reversing gyrator transconductance sign
    `g ↦ -g`: 1. Negates every entry of the 4-node Chern plaquette matrix `G_plaq(-g) = -G_plaq(g)`, 2. Flips every branch current on the `2 × 2` `CircuitGraph 9 12` lattice (`i(-g) e = -(i(g) e)`), reversing boundary
    circulation from clockwise (`+g`) to counter-clockwise (`-g`) everywhere, and 3. Reverses all four perimeter edge currents of any `Mx × Ny` (`0 < Mx, 0 < Ny`) 2D Chern lattice. -/
theorem invented_m102_gyrator_polarity_reversal_flips_topological_chirality
    {Mx Ny : Nat} (hMx : 0 < Mx) (hNy : 0 < Ny) (g : F) :
    (∀ i j : Fin 4,
      m102_plaquette4GyratorMatrix (-g) i j = -(m102_plaquette4GyratorMatrix g i j)) ∧
    (∀ e : Fin 12,
      m102_grid2x2EdgeCurrent (-g) (-g) (-g) (-g) e =
        -(m102_grid2x2EdgeCurrent g g g g e)) ∧
    (∀ y : Nat, y < Ny →
      m102_vertPlaquetteEdgeCurrent (m102_rectPlaquetteField Mx Ny (-g)) 0 y =
        -(m102_vertPlaquetteEdgeCurrent (m102_rectPlaquetteField Mx Ny g) 0 y)) ∧
    (∀ x : Nat, x < Mx →
      m102_horizPlaquetteEdgeCurrent (m102_rectPlaquetteField Mx Ny (-g)) x Ny =
        -(m102_horizPlaquetteEdgeCurrent (m102_rectPlaquetteField Mx Ny g) x Ny)) ∧
    (∀ y : Nat, y < Ny →
      m102_vertPlaquetteEdgeCurrent (m102_rectPlaquetteField Mx Ny (-g)) Mx y =
        -(m102_vertPlaquetteEdgeCurrent (m102_rectPlaquetteField Mx Ny g) Mx y)) ∧
    (∀ x : Nat, x < Mx →
      m102_horizPlaquetteEdgeCurrent (m102_rectPlaquetteField Mx Ny (-g)) x 0 =
        -(m102_horizPlaquetteEdgeCurrent (m102_rectPlaquetteField Mx Ny g) x 0)) := by
  have h_ite_neg : ∀ (p : Prop) [inst : Decidable p], (if p then -g else (0 : F)) = -(if p then g else 0) := by
    intro p inst
    cases inst with
    | isFalse _ => exact neg_zero.symm
    | isTrue _ => rfl
  have h_neg_diff : ∀ a b : F, (-a) - (-b) = -(a - b) := fun a b => by
    rw [sub_eq_add_neg (-a) (-b), neg_neg, neg_sub, sub_eq_add_neg, add_comm]
  have h_not_add : ∀ (n k : Nat), ¬(n + k < k) := by
    intro n k
    induction k with
    | zero => intro h; cases h
    | succ _ ih => intro h; exact ih (pred_le_pred h)
  have h_p := m102_rectPlaquette_perimeter_chiral_circulation hMx hNy g
  have h_n := m102_rectPlaquette_perimeter_chiral_circulation hMx hNy (-g)
  refine ⟨?_, ?_,
          fun y hy => by rw [h_n.1 y hy, h_p.1 y hy],
          fun x hx => by rw [h_n.2.1 x hx, h_p.2.1 x hx],
          fun y hy => by rw [h_n.2.2.1 y hy, h_p.2.2.1 y hy],
          fun x hx => by rw [h_n.2.2.2 x hx, h_p.2.2.2 x hx]⟩
  · intro i j; unfold m102_plaquette4GyratorMatrix m102_antisymmetrizeCoupling m102_plaquette4DirectedWeight
    rw [h_ite_neg, h_ite_neg]
    exact h_neg_diff _ _
  · intro e
    match e with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => show (-g) - (-g) = -(g - g); rw [sub_self, sub_self, neg_zero]
    | ⟨3, _⟩ => show (-g) - (-g) = -(g - g); rw [sub_self, sub_self, neg_zero]
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl
    | ⟨6, _⟩ => rfl
    | ⟨7, _⟩ => rfl
    | ⟨8, _⟩ => show (-g) - (-g) = -(g - g); rw [sub_self, sub_self, neg_zero]
    | ⟨9, _⟩ => show (-g) - (-g) = -(g - g); rw [sub_self, sub_self, neg_zero]
    | ⟨10, _⟩ => rfl
    | ⟨11, _⟩ => rfl
    | ⟨n + 12, h⟩ => exact False.elim (h_not_add n 12 h)

/-- **Flagship Theorem 6 (`invented_m102_heterojunction_chern_domain_wall_one_way_interior_highway`)**: Topological Chern `+1 / -1` Heterojunction Domain-Wall `2 * g` One-Way Interior Highway: Join a `+g` (`Chern +1`)
    lattice half-space (`0 ≤ y < Y_wall`) to a `-g` (`Chern -1`) lattice half-space (`Y_wall ≤ y < Y_max`) along an interior domain-wall seam `y = Y_wall` (and concretely `(g, -g, -g, g)` on `CircuitGraph 9 12`): 1.
    Along the interior domain-wall seam (`y = Y_wall`, and interior edges `e2, e3` on `CircuitGraph 9 12`), the opposite-chirality plaquettes **ADD constructively (`g - (-g) = 2 * g`)**, forming a topologically protected
    `2 * g` one-way interior interconnect highway; 2. All bulk shared edges strictly inside the `+g` domain (`+g - g = 0`) and strictly inside the `-g` domain (`(-g) - (-g) = 0`, plus `e8 = 0, e9 = 0` on `CircuitGraph 9
    12`) still cancel to `0`; 3. Exact nodal KCL (`divergence = 0`) holds everywhere across the heterojunction! -/
theorem invented_m102_heterojunction_chern_domain_wall_one_way_interior_highway
    {Mx y_wall' Y_max : Nat} (h_wall_lt : y_wall' + 1 < Y_max) (g : F) :
    let Y_wall := y_wall' + 1
    let P_dw := m102_chernDomainWallField Mx Y_wall Y_max g
    let i_dw2x2 := m102_grid2x2EdgeCurrent g (-g) (-g) g
    (∀ x : Nat, x < Mx →
      m102_horizPlaquetteEdgeCurrent P_dw x Y_wall = (2 : F) * g) ∧
    (∀ x y' : Nat, x < Mx → y' + 1 < Y_wall →
      m102_horizPlaquetteEdgeCurrent P_dw x (y' + 1) = 0) ∧
    (∀ x y' : Nat, x < Mx → Y_wall ≤ y' → y' + 1 < Y_max →
      m102_horizPlaquetteEdgeCurrent P_dw x (y' + 1) = 0) ∧
    (i_dw2x2 ⟨2, by decide⟩ = (2 : F) * g ∧ i_dw2x2 ⟨3, by decide⟩ = (2 : F) * g ∧
     i_dw2x2 ⟨8, by decide⟩ = 0 ∧ i_dw2x2 ⟨9, by decide⟩ = 0) ∧
    (∀ v : Fin 9, divergence m102_grid2x2Graph i_dw2x2 v = 0) ∧
    (∀ x y : Nat, m102_lattice2DVertexDivergence P_dw x y = 0) := by
  have h_double : g - (-g) = (2 : F) * g := by
    rw [sub_eq_add_neg, neg_neg, ← (m102_two_mul_laws g).1]
  refine ⟨?_, ?_, ?_, ⟨h_double, h_double, sub_self g, sub_self (-g)⟩,
          m102_grid2x2_divergence_zero g (-g) (-g) g,
          m102_lattice2D_vertex_kcl_zero _⟩
  · intro x hx
    have h_lt : y_wall' < y_wall' + 1 := Nat.le.refl
    have h_below : m102_chernDomainWallField Mx (y_wall' + 1) Y_max g x y_wall' = g := by
      unfold m102_chernDomainWallField; rw [if_pos hx, if_pos h_lt]
    have h_above : m102_chernDomainWallField Mx (y_wall' + 1) Y_max g x (y_wall' + 1) = -g := by
      unfold m102_chernDomainWallField; rw [if_pos hx, if_neg (not_lt_self (y_wall' + 1)), if_pos h_wall_lt]
    show m102_chernDomainWallField Mx (y_wall' + 1) Y_max g x y_wall' -
         m102_chernDomainWallField Mx (y_wall' + 1) Y_max g x (y_wall' + 1) = (2 : F) * g
    rw [h_below, h_above]; exact h_double
  · intro x y' hx hy1
    have hy0 : y' < y_wall' + 1 := le_of_succ_le hy1
    have h_b : m102_chernDomainWallField Mx (y_wall' + 1) Y_max g x y' = g := by
      unfold m102_chernDomainWallField; rw [if_pos hx, if_pos hy0]
    have h_a : m102_chernDomainWallField Mx (y_wall' + 1) Y_max g x (y' + 1) = g := by
      unfold m102_chernDomainWallField; rw [if_pos hx, if_pos hy1]
    show m102_chernDomainWallField Mx (y_wall' + 1) Y_max g x y' -
         m102_chernDomainWallField Mx (y_wall' + 1) Y_max g x (y' + 1) = 0
    rw [h_b, h_a, sub_self]
  · intro x y' hx h_ge hy1
    have hy0 : y' < Y_max := le_of_succ_le hy1
    have h_not0 : ¬(y' < y_wall' + 1) := fun hlt => not_lt_self y' (Nat.lt_of_lt_of_le hlt h_ge)
    have h_not1 : ¬(y' + 1 < y_wall' + 1) := fun hlt => h_not0 (le_of_succ_le hlt)
    have h_b : m102_chernDomainWallField Mx (y_wall' + 1) Y_max g x y' = -g := by
      unfold m102_chernDomainWallField; rw [if_pos hx, if_neg h_not0, if_pos hy0]
    have h_a : m102_chernDomainWallField Mx (y_wall' + 1) Y_max g x (y' + 1) = -g := by
      unfold m102_chernDomainWallField; rw [if_pos hx, if_neg h_not1, if_pos hy1]
    show m102_chernDomainWallField Mx (y_wall' + 1) Y_max g x y' -
         m102_chernDomainWallField Mx (y_wall' + 1) Y_max g x (y' + 1) = 0
    rw [h_b, h_a, sub_self]

/-! ### Part 4: Non-Hermitian Topological Signal Funnel (`2 K + 1` Chain) & `16×` / `256×` Concentration Gain -/

/-- Constructive structural natural-number distance `|a - b|` (zero `Nat.sub` truncation pitfalls). -/
def m102_natDist : Nat → Nat → Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => m102_natDist a b
/-- Canonical embedding of `Nat` into `OrderedField F`. -/
def m102_natCast : Nat → F
  | 0 => 0
  | n + 1 => m102_natCast n + 1
/-- Steady-state Non-Hermitian Topological Signal Funnel voltage profile centered at interior apex `K`: `v(k) = r^{|k - K|} * v_apex`. -/
def m102_funnelProfile (K : Nat) (r v_apex : F) (k : Nat) : F := m102_powF r (m102_natDist k K) * v_apex
/-- Asymmetric inward-pointing bond current on bond `b ↔ b + 1` of a `2 K + 1`-node funnel centered at `K`. -/
def m102_funnelBondCurrent (K : Nat) (t_strong t_weak : F) (v : Nat → F) (b : Nat) : F :=
  if b < K then t_strong * v b - t_weak * v (b + 1) else t_weak * v b - t_strong * v (b + 1)
/-- Full nodal KCL operator `(L_funnel v)(k)` at every site `k : Fin (2 * K + 1)`. -/
def m102_funnelNodalKCL (K : Nat) (t_strong t_weak : F) (v : Nat → F) (k : Fin (2 * K + 1)) : F :=
  let iRight := if k.val < 2 * K then m102_funnelBondCurrent K t_strong t_weak v k.val else 0
  let iLeft  := match k.val with | 0 => 0 | k' + 1 => m102_funnelBondCurrent K t_strong t_weak v k'
  iRight - iLeft
/-- Exact structural properties of `m102_natDist`: zero on the diagonal, strictly positive off-diagonal, unit decrement approaching `K` from the left (`b < K`), and unit increment departing `K` on the right (`b ≥ K`). -/
theorem m102_natDist_step_laws : (∀ k : Nat, m102_natDist k k = 0) ∧
    (∀ a b : Nat, a ≠ b → 0 < m102_natDist a b) ∧
    (∀ b K : Nat, b < K → m102_natDist b K = m102_natDist (b + 1) K + 1) ∧
    (∀ b K : Nat, ¬(b < K) → m102_natDist (b + 1) K = m102_natDist b K + 1) := by
  have h_diag : ∀ k : Nat, m102_natDist k k = 0 := fun k => by
    induction k with | zero => rfl | succ _ ih => exact ih
  have h_pos : ∀ a b : Nat, a ≠ b → 0 < m102_natDist a b := fun a => by
    induction a with
    | zero =>
      intro b hne
      cases b with | zero => exact False.elim (hne rfl) | succ b' => exact Nat.zero_lt_succ b'
    | succ a' ih =>
      intro b hne
      cases b with
      | zero => exact Nat.zero_lt_succ a'
      | succ b' => exact ih b' (fun hab => hne (congrArg Nat.succ hab))
  have h_left : ∀ b K : Nat, b < K → m102_natDist b K = m102_natDist (b + 1) K + 1 := fun b => by
    induction b with
    | zero =>
      intro K hlt
      cases K with | zero => exact False.elim (not_lt_self 0 hlt) | succ _ => rfl
    | succ b' ih =>
      intro K hlt
      cases K with
      | zero => cases hlt
      | succ K' => exact ih K' (pred_le_pred hlt)
  have h_right : ∀ b K : Nat, ¬(b < K) → m102_natDist (b + 1) K = m102_natDist b K + 1 := fun b => by
    induction b with
    | zero =>
      intro K hnot
      cases K with | zero => rfl | succ K' => exact False.elim (hnot (Nat.zero_lt_succ K'))
    | succ b' ih =>
      intro K hnot
      cases K with
      | zero => rfl
      | succ K' => exact ih K' (fun hlt => hnot (Nat.succ_lt_succ hlt))
  exact ⟨h_diag, h_pos, h_left, h_right⟩
/-- Strict positivity `0 < r^d` for `0 < r`. -/
theorem m102_powF_pos {r : F} (hr : (0 : F) < r) : ∀ d : Nat, (0 : F) < m102_powF r d
  | 0 => OrderedField.zero_lt_one
  | d + 1 => OrderedField.mul_pos hr (m102_powF_pos hr d)
/-- Strict exponential decay `d1 < d2 → r^d2 < r^d1` whenever `0 < r < 1`. -/
theorem m102_powF_strict_anti {r : F} (hr0 : (0 : F) < r) (hr1 : r < 1) :
    ∀ {d1 d2 : Nat}, d1 < d2 → m102_powF r d2 < m102_powF r d1 := by
  have h_step : ∀ n : Nat, m102_powF r (n + 1) < m102_powF r n := fun n => by
    show r * m102_powF r n < m102_powF r n
    have hm := mul_lt_mul_of_pos_right hr1 (m102_powF_pos hr0 n)
    rw [one_mul] at hm
    exact hm
  intro d1 d2 hlt
  induction hlt with
  | refl => exact h_step d1
  | step _ ih => exact OrderedField.lt_trans (h_step _) ih
/-- Explicit quantitative Bernoulli decay envelope `r^d ≤ inv (1 + d * ((1 - r) / r))` over any `OrderedField F`. -/
theorem m102_powF_bernoulli_decay_bound {r : F} (hr0 : (0 : F) < r) (hr1 : r < 1) (d : Nat) :
    m102_powF r d ≤ inv (1 + m102_natCast d * ((1 - r) / r)) := by
  let eps := (1 - r) / r
  have heps : (0 : F) < eps := div_pos (sub_pos_of_lt hr1) hr0
  have h1eps_pos : (0 : F) < 1 + eps := add_pos OrderedField.zero_lt_one heps
  have h_pair_one : r * (1 + eps) = 1 := by
    unfold eps
    rw [mul_add, mul_one, mul_div_cancel_left (1 - r) (ne_of_gt hr0), add_comm r (1 - r), sub_add_cancel]
  have h_pow_pair : ∀ n : Nat, m102_powF r n * m102_powF (1 + eps) n = 1 := fun n => by
    induction n with
    | zero => exact mul_one 1
    | succ n' ih =>
      show (r * m102_powF r n') * ((1 + eps) * m102_powF (1 + eps) n') = 1; rw [mul_mul_mul_comm, h_pair_one, ih, mul_one]
  have h_cast_nn : ∀ n : Nat, (0 : F) ≤ m102_natCast n := fun n => by
    induction n with
    | zero => exact le_refl 0
    | succ _ ih => exact add_nonneg ih (le_of_lt OrderedField.zero_lt_one)
  have h_bern : ∀ n : Nat, 1 + m102_natCast n * eps ≤ m102_powF (1 + eps) n := fun n => by
    induction n with
    | zero =>
      show 1 + 0 * eps ≤ 1; rw [zero_mul, add_zero]; exact le_refl 1
    | succ n' ih =>
      have h_mul := (m102_mul_le_mul_of_nonneg ih (le_of_lt h1eps_pos)).1
      have h_low : 1 + m102_natCast (n' + 1) * eps ≤ (1 + eps) * (1 + m102_natCast n' * eps) := by
        show 1 + (m102_natCast n' + 1) * eps ≤ (1 + eps) * (1 + m102_natCast n' * eps)
        have h_expand : (1 + eps) * (1 + m102_natCast n' * eps) =
            (1 + (m102_natCast n' + 1) * eps) + eps * (m102_natCast n' * eps) := by
          rw [add_mul 1 eps _, one_mul, mul_add eps 1 _, mul_one,
              add_mul (m102_natCast n') 1 eps, one_mul,
              ← add_assoc (1 + m102_natCast n' * eps) eps _, add_assoc 1 (m102_natCast n' * eps) eps]
        rw [h_expand]
        have h0 := hyst_add_le_add (le_refl (1 + (m102_natCast n' + 1) * eps))
          (mul_nonneg (le_of_lt heps) (mul_nonneg (h_cast_nn n') (le_of_lt heps)))
        rw [add_zero] at h0
        exact h0
      exact hyst_le_trans h_low h_mul
  have hA_pos : (0 : F) < 1 + m102_natCast d * eps :=
    add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (mul_nonneg (h_cast_nn d) (le_of_lt heps))
  have h_rd_A : m102_powF r d * (1 + m102_natCast d * eps) ≤ 1 := by
    have hm := (m102_mul_le_mul_of_nonneg (h_bern d) (le_of_lt (m102_powF_pos hr0 d))).1
    rw [h_pow_pair d] at hm
    exact hm
  have h_fin := (m102_mul_le_mul_of_nonneg h_rd_A (le_of_lt (inv_pos hA_pos))).2
  rw [mul_assoc, mul_inv_cancel (ne_of_gt hA_pos), mul_one, one_mul] at h_fin
  exact h_fin
/-- Every directed bond current in the `2 K + 1`-node non-Hermitian funnel vanishes identically on the exponential apex-centered steady-state profile `v(k) = (t_weak / t_strong)^{|k - K|} * v_apex`. -/
theorem m102_funnelBondCurrent_zero_on_profile
    (K : Nat) {t_strong t_weak : F} (hs_ne : t_strong ≠ 0) (v_apex : F) (b : Nat) :
    m102_funnelBondCurrent K t_strong t_weak
      (m102_funnelProfile K (t_weak / t_strong) v_apex) b = 0 := by
  have h_dist := m102_natDist_step_laws
  unfold m102_funnelBondCurrent m102_funnelProfile
  cases (inferInstance : Decidable (b < K)) with
  | isTrue hlt =>
    rw [if_pos hlt, h_dist.2.2.1 b K hlt]
    show t_strong * (((t_weak / t_strong) * m102_powF (t_weak / t_strong) (m102_natDist (b + 1) K)) * v_apex) -
         t_weak * (m102_powF (t_weak / t_strong) (m102_natDist (b + 1) K) * v_apex) = 0
    rw [mul_assoc (t_weak / t_strong), ← mul_assoc t_strong (t_weak / t_strong),
        mul_div_cancel_left t_weak hs_ne, sub_self]
  | isFalse hge =>
    rw [if_neg hge, h_dist.2.2.2 b K hge]
    show t_weak * (m102_powF (t_weak / t_strong) (m102_natDist b K) * v_apex) -
         t_strong * (((t_weak / t_strong) * m102_powF (t_weak / t_strong) (m102_natDist b K)) * v_apex) = 0
    rw [mul_assoc (t_weak / t_strong), ← mul_assoc t_strong (t_weak / t_strong),
        mul_div_cancel_left t_weak hs_ne, sub_self]

/-- **Flagship Theorem 7 (`invented_m102_non_hermitian_topological_funnel_universal_interior_harvesting`)**: The Non-Hermitian Topological Signal Funnel (`2 K + 1`-Node Universal Interior Harvesting): For any half-width
    `K : Nat`, inward-biased active couplings `0 < t_weak < t_strong` (`r = t_weak / t_strong ∈ (0, 1)`), and positive apex amplitude `0 < v_apex`: 1. `0 < r ∧ r < 1`; 2. `v(k) = r^{|k - K|} * v_apex` is an **exact
    zero-mode steady state** satisfying `m102_funnelNodalKCL K t_strong t_weak v k = 0` at EVERY node `k : Fin (2 * K + 1)`; 3. `v(K) = v_apex`, and `v` **peaks strictly and uniquely at the interior harvest pixel `K`**
    (`0 < v(k) ∧ v(k) < v(K)` for every `k ≠ K`); 4. `v(d) = r^d * v_apex` decays strictly step-by-step (`r^(d+1) * v_apex < r^d * v_apex`) and obeys the explicit algebraic decay envelope `r^d * v_apex ≤ inv (1 + d * ((1
    - r) / r)) * v_apex` into both edges! -/
theorem invented_m102_non_hermitian_topological_funnel_universal_interior_harvesting
    (K : Nat) {t_strong t_weak v_apex : F}
    (hw_pos : (0 : F) < t_weak) (hw_lt_s : t_weak < t_strong) (hv_pos : (0 : F) < v_apex) :
    let r := t_weak / t_strong
    let v := m102_funnelProfile K r v_apex
    ((0 : F) < r ∧ r < 1) ∧
    (∀ k : Fin (2 * K + 1), m102_funnelNodalKCL K t_strong t_weak v k = 0) ∧
    (v K = v_apex ∧ ∀ k : Fin (2 * K + 1), k.val ≠ K → (0 : F) < v k.val ∧ v k.val < v K) ∧
    (∀ d : Nat,
      m102_powF r (d + 1) * v_apex < m102_powF r d * v_apex ∧
      m102_powF r d * v_apex ≤ inv (1 + m102_natCast d * ((1 - r) / r)) * v_apex) := by
  have hs_pos : (0 : F) < t_strong := OrderedField.lt_trans hw_pos hw_lt_s
  have hs_ne : t_strong ≠ 0 := ne_of_gt hs_pos
  let r := t_weak / t_strong
  have hr0 : (0 : F) < r := div_pos hw_pos hs_pos
  have hr1 : r < 1 := by
    show t_weak / t_strong < 1; rw [div_eq_mul_inv]
    have hm := mul_lt_mul_of_pos_right hw_lt_s (inv_pos hs_pos)
    rw [mul_inv_cancel hs_ne] at hm
    exact hm
  have h_dist := m102_natDist_step_laws
  have hvK : m102_funnelProfile K r v_apex K = v_apex := by
    unfold m102_funnelProfile; rw [h_dist.1 K]; exact one_mul v_apex
  refine ⟨⟨hr0, hr1⟩, ?_, ⟨hvK, ?_⟩, ?_⟩
  · intro k; dsimp only [m102_funnelNodalKCL]
    have h_rz : (if k.val < 2 * K then m102_funnelBondCurrent K t_strong t_weak (m102_funnelProfile K r v_apex) k.val else 0) = 0 := by
      cases (inferInstance : Decidable (k.val < 2 * K)) with
      | isTrue hk => rw [if_pos hk]; exact m102_funnelBondCurrent_zero_on_profile K hs_ne v_apex k.val
      | isFalse hk => exact if_neg hk
    have h_lz : (match k.val with | 0 => (0 : F) | k' + 1 => m102_funnelBondCurrent K t_strong t_weak (m102_funnelProfile K r v_apex) k') = 0 := by
      cases k.val with | zero => rfl | succ k' => exact m102_funnelBondCurrent_zero_on_profile K hs_ne v_apex k'
    rw [h_rz, h_lz, sub_self]
  · intro k hne
    rw [hvK]
    unfold m102_funnelProfile
    refine ⟨OrderedField.mul_pos (m102_powF_pos hr0 _) hv_pos, ?_⟩
    have h_pow_lt1 : m102_powF r (m102_natDist k.val K) < 1 :=
      m102_powF_strict_anti hr0 hr1 (h_dist.2.1 k.val K hne)
    have hm := mul_lt_mul_of_pos_right h_pow_lt1 hv_pos
    rw [one_mul] at hm
    exact hm
  · intro d
    have h_lt : m102_powF r (d + 1) < m102_powF r d :=
      m102_powF_strict_anti hr0 hr1 (Nat.le.refl : d + 1 ≤ d + 1)
    exact ⟨mul_lt_mul_of_pos_right h_lt hv_pos,
           (m102_mul_le_mul_of_nonneg (m102_powF_bernoulli_decay_bound hr0 hr1 d) (le_of_lt hv_pos)).2⟩
/-- Exact algebraic identities `2^4 = 4 * 4` (`16`), `(1 / 2)^4 * (4 * 4) = 1`, `1 < 2`, and `1 < (4 * 4)^2` (`256`). -/
theorem m102_pow2_four_and_half_four_identities : m102_powF (2 : F) 4 = (4 : F) * 4 ∧
    m102_powF ((1 : F) / 2) 4 * ((4 : F) * 4) = 1 ∧
    (1 : F) < 2 ∧
    (1 : F) < sq ((4 : F) * 4) := by
  have h22 : (2 : F) * 2 = 4 := by rw [(m102_two_mul_laws (2 : F)).1]; rfl
  have h_pow2_4 : m102_powF (2 : F) 4 = (4 : F) * 4 := by
    show 2 * (2 * (2 * (2 * 1))) = (4 : F) * 4; rw [mul_one, h22, ← mul_assoc 2 2 4, h22]
  have h_pair : ∀ n : Nat, m102_powF ((1 : F) / 2) n * m102_powF (2 : F) n = 1 := fun n => by
    induction n with
    | zero => exact mul_one 1
    | succ n' ih =>
      show (((1 : F) / 2) * m102_powF ((1 : F) / 2) n') * (2 * m102_powF (2 : F) n') = 1
      rw [mul_mul_mul_comm, div_mul_cancel 1 two_ne_zero, ih, mul_one]
  have h_half4 : m102_powF ((1 : F) / 2) 4 * ((4 : F) * 4) = 1 := by
    rw [← h_pow2_4]; exact h_pair 4
  have h1_lt_2 : (1 : F) < 2 := by
    have h : (1 : F) + 0 < (1 : F) + 1 := OrderedField.add_lt_add_left OrderedField.zero_lt_one 1
    rw [add_zero] at h
    exact h
  have h2_lt_4 : (2 : F) < 4 := by
    have h : (2 : F) + 0 < (2 : F) + 2 := OrderedField.add_lt_add_left two_pos 2
    rw [add_zero] at h
    exact h
  have h1_lt_4 : (1 : F) < 4 := OrderedField.lt_trans h1_lt_2 h2_lt_4
  have h1_lt_16 : (1 : F) < (4 : F) * 4 := by
    have hm := mul_lt_mul_of_pos_left h1_lt_4 four_pos
    rw [mul_one] at hm
    exact OrderedField.lt_trans h1_lt_4 hm
  have h1_lt_256 : (1 : F) < sq ((4 : F) * 4) := by
    unfold sq
    have hm := mul_lt_mul_of_pos_left h1_lt_16 (OrderedField.mul_pos four_pos four_pos)
    rw [mul_one] at hm
    exact OrderedField.lt_trans h1_lt_16 hm
  exact ⟨h_pow2_4, h_half4, h1_lt_2, h1_lt_256⟩

/-- **Flagship Theorem 8 (`invented_m102_exponential_funnel_concentration_gain_over_uniform_chain`)**: Exponential `16×` Voltage & `256×` Power Concentration Gain Over a Uniform Hermitian Chain: At asymmetric ratio `r =
    1 / 2` and `K = 4` cells per side (`9`-node funnel `0 .. 4 .. 8`), for every non-zero apex amplitude `v_apex ≠ 0`: 1. A uniform Hermitian chain (`r = 1`) has flat profile (`v_unif(4) / v_unif(0) = 1`, `sq (v_unif 4)
    / sq (v_unif 0) = 1`, zero spatial concentration); 2. The non-Hermitian funnel achieves **exact `2^4 = 16×` (`4 * 4`) apex-to-boundary voltage concentration** (`v(4) / v(0) = 4 * 4` and `v(4) / v(8) = 4 * 4`); 3.
    Apex power density exceeds both left and right boundary power densities by **`16^2 = 256×` (`sq (4 * 4) = (4 * 4) * (4 * 4) > 1`)**! -/
theorem invented_m102_exponential_funnel_concentration_gain_over_uniform_chain {v_apex : F} (hv : v_apex ≠ 0) :
    let v_unif := m102_funnelProfile 4 1 v_apex
    let v_fun  := m102_funnelProfile 4 ((1 : F) / 2) v_apex
    (v_unif 4 / v_unif 0 = 1 ∧ sq (v_unif 4) / sq (v_unif 0) = 1) ∧
    (v_fun 4 = v_apex ∧ v_fun 0 = v_fun 8) ∧
    (v_fun 4 / v_fun 0 = m102_powF (2 : F) 4 ∧
     v_fun 4 / v_fun 0 = (4 : F) * 4 ∧
     v_fun 4 / v_fun 8 = (4 : F) * 4) ∧
    (sq (v_fun 4) / sq (v_fun 0) = sq ((4 : F) * 4) ∧
     sq (v_fun 4) / sq (v_fun 8) = ((4 : F) * 4) * ((4 : F) * 4) ∧
     (1 : F) < sq ((4 : F) * 4)) := by
  have h_id := m102_pow2_four_and_half_four_identities (F := F)
  have h_unif4 : m102_funnelProfile 4 (1 : F) v_apex 4 = v_apex := one_mul v_apex
  have h_unif0 : m102_funnelProfile 4 (1 : F) v_apex 0 = v_apex := by
    show (1 * (1 * (1 * (1 * 1)))) * v_apex = v_apex
    repeat rw [one_mul]
  have h_sq_ne : sq v_apex ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hv)
  have h_fun4 : m102_funnelProfile 4 ((1 : F) / 2) v_apex 4 = v_apex := one_mul v_apex
  have h_fun0_eq : m102_funnelProfile 4 ((1 : F) / 2) v_apex 0 = m102_powF ((1 : F) / 2) 4 * v_apex := rfl
  have h_fun8_eq : m102_funnelProfile 4 ((1 : F) / 2) v_apex 8 = m102_powF ((1 : F) / 2) 4 * v_apex := rfl
  have h_edge_mul16 : (m102_powF ((1 : F) / 2) 4 * v_apex) * ((4 : F) * 4) = v_apex := by
    rw [mul_assoc, mul_comm v_apex ((4 : F) * 4), ← mul_assoc, h_id.2.1, one_mul]
  have h_edge_ne : m102_powF ((1 : F) / 2) 4 * v_apex ≠ 0 :=
    mul_ne_zero (ne_of_gt (m102_powF_pos (div_pos OrderedField.zero_lt_one two_pos) 4)) hv
  have h_v_ratio : v_apex / (m102_powF ((1 : F) / 2) 4 * v_apex) = (4 : F) * 4 :=
    ((eq_div_iff_mul_eq h_edge_ne).mpr h_edge_mul16).symm
  have h_sq_edge_ne : sq (m102_powF ((1 : F) / 2) 4 * v_apex) ≠ 0 :=
    ne_of_gt (sq_pos_of_ne_zero h_edge_ne)
  have h_sq_mul256 : sq (m102_powF ((1 : F) / 2) 4 * v_apex) * sq ((4 : F) * 4) = sq v_apex := by
    unfold sq
    rw [mul_mul_mul_comm, h_edge_mul16]
  have h_p_ratio : sq v_apex / sq (m102_powF ((1 : F) / 2) 4 * v_apex) = sq ((4 : F) * 4) :=
    ((eq_div_iff_mul_eq h_sq_edge_ne).mpr h_sq_mul256).symm
  refine ⟨?_, ⟨h_fun4, rfl⟩, ?_, ?_⟩
  · rw [h_unif4, h_unif0, div_eq_mul_inv v_apex v_apex, mul_inv_cancel hv,
        div_eq_mul_inv (sq v_apex) (sq v_apex), mul_inv_cancel h_sq_ne]
    exact ⟨rfl, rfl⟩
  · rw [h_fun4, h_fun0_eq, h_fun8_eq, h_v_ratio, h_id.1]
    exact ⟨rfl, rfl, rfl⟩
  · rw [h_fun4, h_fun0_eq, h_fun8_eq, h_p_ratio]
    exact ⟨rfl, rfl, h_id.2.2.2⟩

/-! ### Part 5: Critical Non-Hermitian Skin Effect (`CNHSE`) Bipolar Ladder Topological Transition -/

/-- Decoupled Chain-A Left-localized boundary skin eigenmode `v_A(k) = r^k` on an `(L + 1)`-site chain. -/
def m102_cnhseChainAUncoupled {L : Nat} (r : F) (k : Fin (L + 1)) : F := m102_powF r k.val
/-- Decoupled Chain-B Right-localized boundary skin eigenmode `v_B(k) = r^{L - k}` on an `(L + 1)`-site chain. -/
def m102_cnhseChainBUncoupled {L : Nat} (r : F) (k : Fin (L + 1)) : F := m102_powF r (L - k.val)
/-- Inter-chain rung exchange current `I_rung(k) = δ_couple * (v_A(k) - v_B(k))` at rung `k`. -/
def m102_cnhseRungCurrent {L : Nat} (delta_couple : F) (vA vB : Fin (L + 1) → F) (k : Fin (L + 1)) : F :=
  delta_couple * (vA k - vB k)
/-- Coupled bipolar CNHSE conveyor-belt Chain-A nodal KCL at site `k : Fin (L + 1)`. -/
def m102_cnhseCoupledKCL_A (L : Nat) (t_strong t_weak delta_couple : F)
    (vA vB : Fin (L + 1) → F) (k : Fin (L + 1)) : F :=
  let iOutRight :=
    if hk : k.val < L then t_strong * vA k - t_weak * vA ⟨k.val + 1, Nat.succ_lt_succ hk⟩
    else delta_couple * vA ⟨L, Nat.lt_succ_self L⟩
  let iInLeft :=
    match k.val with
    | 0 => delta_couple * vB ⟨0, Nat.zero_lt_succ L⟩
    | k' + 1 =>
      if hk' : k' < L then t_strong * vA ⟨k', Nat.lt_succ_of_lt hk'⟩ - t_weak * vA ⟨k' + 1, Nat.succ_lt_succ hk'⟩
      else 0
  (iOutRight - iInLeft) + delta_couple * (vA k - vB k)
/-- Coupled bipolar CNHSE conveyor-belt Chain-B nodal KCL at site `k : Fin (L + 1)`. -/
def m102_cnhseCoupledKCL_B (L : Nat) (t_strong t_weak delta_couple : F)
    (vA vB : Fin (L + 1) → F) (k : Fin (L + 1)) : F :=
  let iInRight :=
    if hk : k.val < L then t_strong * vB ⟨k.val + 1, Nat.succ_lt_succ hk⟩ - t_weak * vB k
    else delta_couple * vA ⟨L, Nat.lt_succ_self L⟩
  let iOutLeft :=
    match k.val with
    | 0 => delta_couple * vB ⟨0, Nat.zero_lt_succ L⟩
    | k' + 1 =>
      if hk' : k' < L then t_strong * vB ⟨k' + 1, Nat.succ_lt_succ hk'⟩ - t_weak * vB ⟨k', Nat.lt_succ_of_lt hk'⟩
      else 0
  (iOutLeft - iInRight) + delta_couple * (vB k - vA k)
/-- At `δ_couple = 0`, the opposite-chirality boundary skin modes `v_A(k) = r^k` and `v_B(k) = r^{L - k}` have exact sitewise overlap `v_A(k) * v_B(k) = r^L` (`= r^{N - 1}`) uniformly at every rung `k : Fin (L + 1)`. -/
theorem m102_cnhse_sitewise_overlap_identity (L : Nat) (r : F) (k : Fin (L + 1)) :
    m102_cnhseChainAUncoupled r k * m102_cnhseChainBUncoupled r k = m102_powF r L := by
  have h_nat_sum : ∀ a b : Nat, a < b + 1 → a + (b - a) = b := fun a => by
    induction a with
    | zero => intro b _; rw [Nat.zero_add, Nat.sub_zero]
    | succ a' ih =>
      intro b hlt
      cases b with
      | zero => cases pred_le_pred hlt
      | succ b' =>
        rw [Nat.succ_sub_succ, Nat.succ_add]
        exact congrArg Nat.succ (ih b' (pred_le_pred hlt))
  unfold m102_cnhseChainAUncoupled m102_cnhseChainBUncoupled
  rw [← m102_powF_add r k.val (L - k.val), h_nat_sum k.val L k.isLt]

/-- **Flagship Theorem 9 (`invented_m102_critical_non_hermitian_skin_effect_bipolar_ladder_transition`)**: Critical Non-Hermitian Skin Effect (`CNHSE`) Bipolar Ladder Topological Transition: Couple two
    opposite-skin-direction `(L + 1)`-site chains (`L = N - 1 > 0`, `0 < t_weak < t_strong`, `r = t_weak / t_strong ∈ (0, 1)`) via inter-chain coupling `δ_couple`: 1. **Decoupled Regime (`δ_couple = 0`)**: Chain A
    (`v_A(k) = r^k`, peaked `1` at Left edge `0`) and Chain B (`v_B(k) = r^{L - k}`, peaked `1` at Right edge `L`) live at opposite boundaries with exponentially small overlap `v_A(k) * v_B(k) = r^L < 1` and zero rung
    current (`I_rung = 0`); 2. **Coupling Turn-On (`δ_couple ≠ 0`)**: Induces strictly non-zero opposite-sign inter-chain boundary currents `I_rung(0) = δ_couple * (1 - r^L) ≠ 0` and `I_rung(L) = -I_rung(0) ≠ 0`; 3.
    **Global Circulating Loop State (`δ_couple = t_strong - t_weak > 0`)**: Transitions into a **100% delocalized uniform global circulating loop** (`v_A(k) = v_0, v_B(k) = v_0`, end-to-end ratio `1` instead of `r^L`)
    with exact `KCL = 0` everywhere and circulating current `I_loop > 0`! -/
theorem invented_m102_critical_non_hermitian_skin_effect_bipolar_ladder_transition
    {L : Nat} (hL : 0 < L) {t_strong t_weak v0 : F}
    (hw_pos : (0 : F) < t_weak) (hw_lt_s : t_weak < t_strong) (hv0 : (0 : F) < v0) :
    let r := t_weak / t_strong
    let vA_dec : Fin (L + 1) → F := m102_cnhseChainAUncoupled r
    let vB_dec : Fin (L + 1) → F := m102_cnhseChainBUncoupled r
    let k0 : Fin (L + 1) := ⟨0, Nat.zero_lt_succ L⟩
    let kL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
    let delta_crit := t_strong - t_weak
    let v_loop : Fin (L + 1) → F := fun _ => v0
    (vA_dec k0 = 1 ∧ vA_dec kL = m102_powF r L ∧
     vB_dec kL = 1 ∧ vB_dec k0 = m102_powF r L ∧
     m102_powF r L < 1 ∧
     (∀ k : Fin (L + 1), vA_dec k * vB_dec k = m102_powF r L) ∧
     (∀ k : Fin (L + 1), m102_cnhseRungCurrent 0 vA_dec vB_dec k = 0)) ∧
    (∀ delta_couple : F, delta_couple ≠ 0 →
      m102_cnhseRungCurrent delta_couple vA_dec vB_dec k0 ≠ 0 ∧
      m102_cnhseRungCurrent delta_couple vA_dec vB_dec kL =
        -(m102_cnhseRungCurrent delta_couple vA_dec vB_dec k0)) ∧
    ((∀ k : Fin (L + 1),
       m102_cnhseCoupledKCL_A L t_strong t_weak delta_crit v_loop v_loop k = 0 ∧
       m102_cnhseCoupledKCL_B L t_strong t_weak delta_crit v_loop v_loop k = 0) ∧
     v_loop kL / v_loop k0 = 1 ∧
     (0 : F) < delta_crit * v0) := by
  have hs_pos : (0 : F) < t_strong := OrderedField.lt_trans hw_pos hw_lt_s
  let r := t_weak / t_strong
  have hr0 : (0 : F) < r := div_pos hw_pos hs_pos
  have hr1 : r < 1 := by
    show t_weak / t_strong < 1; rw [div_eq_mul_inv]
    have hm := mul_lt_mul_of_pos_right hw_lt_s (inv_pos hs_pos)
    rw [mul_inv_cancel (ne_of_gt hs_pos)] at hm
    exact hm
  have hrL_lt1 : m102_powF r L < 1 := m102_powF_strict_anti hr0 hr1 hL
  let k0 : Fin (L + 1) := ⟨0, Nat.zero_lt_succ L⟩
  let kL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  have hvA0 : m102_cnhseChainAUncoupled r k0 = 1 := rfl
  have hvAL : m102_cnhseChainAUncoupled r kL = m102_powF r L := rfl
  have hvBL : m102_cnhseChainBUncoupled r kL = 1 := by
    unfold m102_cnhseChainBUncoupled; show m102_powF r (L - L) = 1; rw [Nat.sub_self]; rfl
  have hvB0 : m102_cnhseChainBUncoupled r k0 = m102_powF r L := by
    unfold m102_cnhseChainBUncoupled; show m102_powF r (L - 0) = m102_powF r L; rw [Nat.sub_zero]
  refine ⟨⟨hvA0, hvAL, hvBL, hvB0, hrL_lt1,
           m102_cnhse_sitewise_overlap_identity L r, fun _ => zero_mul _⟩, ?_, ?_⟩
  · intro delta_couple h_dne
    refine ⟨?_, ?_⟩
    · unfold m102_cnhseRungCurrent
      rw [hvA0, hvB0]
      exact mul_ne_zero h_dne (ne_of_gt (sub_pos_of_lt hrL_lt1))
    · unfold m102_cnhseRungCurrent
      rw [hvAL, hvBL, hvA0, hvB0, ← neg_sub (1 : F) (m102_powF r L), mul_neg]
  · refine ⟨?_, by show v0 / v0 = 1; rw [div_eq_mul_inv, mul_inv_cancel (ne_of_gt hv0)],
            OrderedField.mul_pos (sub_pos_of_lt hw_lt_s) hv0⟩
    intro k
    have h_bond : t_strong * v0 - t_weak * v0 = (t_strong - t_weak) * v0 := (sub_mul t_strong t_weak v0).symm
    have h_if : (if _ : k.val < L then t_strong * v0 - t_weak * v0 else (t_strong - t_weak) * v0) =
                (t_strong - t_weak) * v0 := by
      cases (inferInstance : Decidable (k.val < L)) with
      | isTrue hk => rw [dif_pos hk, h_bond]
      | isFalse hk => rw [dif_neg hk]
    have h_m : (match k.val with
                | 0 => (t_strong - t_weak) * v0
                | k' + 1 => if _ : k' < L then t_strong * v0 - t_weak * v0 else 0) =
               (t_strong - t_weak) * v0 := by
      cases hkv : k.val with
      | zero => rfl
      | succ k' =>
        have hk'_lt : k' < L := by
          have hk_lt := k.isLt; rw [hkv] at hk_lt; exact pred_le_pred hk_lt
        dsimp only
        rw [dif_pos hk'_lt, h_bond]
    refine ⟨?_, ?_⟩
    · dsimp only [m102_cnhseCoupledKCL_A]
      rw [h_if, h_m, sub_self, sub_self v0, mul_zero, add_zero]
    · dsimp only [m102_cnhseCoupledKCL_B]
      rw [h_m, h_if, sub_self, sub_self v0, mul_zero, add_zero]

/-! ### Part 6: 2D Corner Skin Hybrid Exponential Area Compression & Active Funnel Power-Rail First-Law Balance -/

/-- Separable 2D Corner Skin Eigenmode `v(x, y) = (r_x^x * r_y^y) * v_{0,0}` localized at `0D` corner `(0, 0)`. -/
def m102_cornerSkin2DMode (rx ry v00 : F) (x y : Nat) : F := (m102_powF rx x * m102_powF ry y) * v00
/-- 2D asymmetric non-Hermitian horizontal bond flux `I_x(x, y) = tx_weak * v(x, y) - tx_strong * v(x + 1, y)`. -/
def m102_corner2DBondX (tx_strong tx_weak : F) (v : Nat → Nat → F) (x y : Nat) : F :=
  tx_weak * v x y - tx_strong * v (x + 1) y
/-- 2D asymmetric non-Hermitian vertical bond flux `I_y(x, y) = ty_weak * v(x, y) - ty_strong * v(x, y + 1)`. -/
def m102_corner2DBondY (ty_strong ty_weak : F) (v : Nat → Nat → F) (x y : Nat) : F :=
  ty_weak * v x y - ty_strong * v x (y + 1)
/-- Full 2D `(Nx × Ny)` open-boundary non-Hermitian lattice nodal KCL operator at site `(x, y)`. -/
def m102_corner2DNodalKCL (Nx Ny : Nat) (tx_strong tx_weak ty_strong ty_weak : F)
    (v : Nat → Nat → F) (x y : Nat) : F :=
  let ixOut := if x + 1 < Nx then m102_corner2DBondX tx_strong tx_weak v x y else 0
  let ixIn  := match x with | 0 => 0 | x' + 1 => m102_corner2DBondX tx_strong tx_weak v x' y
  let iyOut := if y + 1 < Ny then m102_corner2DBondY ty_strong ty_weak v x y else 0
  let iyIn  := match y with | 0 => 0 | y' + 1 => m102_corner2DBondY ty_strong ty_weak v x y'
  (ixOut - ixIn) + (iyOut - iyIn)
/-- Exact finite geometric series identity `(1 - r) * ∑_{k < N} r^k = 1 - r^N` and area-independent upper bound `∑_{k < N} r^k < inv (1 - r)` (`0 < r < 1`) over any `OrderedField F`. -/
theorem m102_geometric_finSum_closed_form_and_bound (r : F) (N : Nat) :
    (1 - r) * finSum N (fun k => m102_powF r k.val) = 1 - m102_powF r N ∧
    ((0 : F) < r → r < 1 → finSum N (fun k => m102_powF r k.val) < inv (1 - r)) := by
  have h_id : ∀ (M : Nat), (1 - r) * finSum M (fun k => m102_powF r k.val) = 1 - m102_powF r M := by
    intro M
    induction M with
    | zero => show (1 - r) * 0 = 1 - 1; rw [mul_zero, sub_self]
    | succ n ih =>
      have h_head : finSum n (fun i => m102_powF r (castSuccFin i).val) =
                    finSum n (fun i => m102_powF r i.val) := rfl
      show (1 - r) * (finSum n (fun i => m102_powF r (castSuccFin i).val) + m102_powF r n) =
           1 - (r * m102_powF r n)
      rw [h_head, mul_add, ih, sub_mul 1 r (m102_powF r n),
          one_mul, sub_add_sub_cancel 1 (m102_powF r n) (r * m102_powF r n)]
  refine ⟨h_id N, ?_⟩
  intro hr0 hr1
  have h1mr_pos : (0 : F) < 1 - r := sub_pos_of_lt hr1
  have h_lt1 : (1 - r) * finSum N (fun k => m102_powF r k.val) < 1 := by
    rw [h_id N]
    have h1 := OrderedField.add_lt_add_left (m102_powF_pos hr0 N) (1 - m102_powF r N)
    rw [add_zero, sub_add_cancel] at h1
    exact h1
  have hm := mul_lt_mul_of_pos_left h_lt1 (inv_pos h1mr_pos)
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt h1mr_pos), one_mul, mul_one] at hm
  exact hm

/-- **Flagship Theorem 10 (`invented_m102_2d_corner_skin_hybrid_exponential_area_compression`)**: 2D Corner Skin Effect (`N_x × N_y` Area-to-`0D` Corner Exponential Compression): On any `2D` `(N_x × N_y)` asymmetric
    non-Hermitian lattice (`0 < tx_weak < tx_strong`, `0 < ty_weak < ty_strong`, `rx = tx_weak / tx_strong ∈ (0, 1)`, `ry = ty_weak / ty_strong ∈ (0, 1)`, `0 < v00`): 1. `v(x, y) = (rx^x * ry^y) * v00` is an **exact 2D
    steady-state zero-mode** (`KCL = 0` everywhere); 2. `v(0, 0) = v00`, `v` decays strictly along both `x` and `y`, and `0 < v(x, y) < v(0, 0)` at EVERY non-origin site `(x, y)` (`0 < x ∨ 0 < y`); 3. The `2D` area sum
    factorizes separably and obeys the **area-independent `2D → 0D` compression bound** `∑_{x < Nx} ∑_{y < Ny} v(x, y) < (inv (1 - rx) * inv (1 - ry)) * v(0, 0)` for ALL chip sizes `Nx, Ny`! -/
theorem invented_m102_2d_corner_skin_hybrid_exponential_area_compression
    (Nx Ny : Nat) {tx_strong tx_weak ty_strong ty_weak v00 : F}
    (hxw : (0 : F) < tx_weak) (hxl : tx_weak < tx_strong)
    (hyw : (0 : F) < ty_weak) (hyl : ty_weak < ty_strong)
    (hv00 : (0 : F) < v00) :
    let rx := tx_weak / tx_strong
    let ry := ty_weak / ty_strong
    let v := m102_cornerSkin2DMode rx ry v00
    ((0 : F) < rx ∧ rx < 1 ∧ (0 : F) < ry ∧ ry < 1) ∧
    (∀ x y : Nat, m102_corner2DNodalKCL Nx Ny tx_strong tx_weak ty_strong ty_weak v x y = 0) ∧
    (v 0 0 = v00 ∧
     (∀ x y : Nat, v (x + 1) y < v x y ∧ v x (y + 1) < v x y) ∧
     (∀ x y : Nat, (0 < x ∨ 0 < y) → (0 : F) < v x y ∧ v x y < v 0 0)) ∧
    (finSum Nx (fun x => finSum Ny (fun y => v x.val y.val)) =
       (finSum Nx (fun x => m102_powF rx x.val) * finSum Ny (fun y => m102_powF ry y.val)) * v00 ∧
     finSum Nx (fun x => finSum Ny (fun y => v x.val y.val)) <
       (inv (1 - rx) * inv (1 - ry)) * v 0 0) := by
  have hxs : (0 : F) < tx_strong := OrderedField.lt_trans hxw hxl
  have hys : (0 : F) < ty_strong := OrderedField.lt_trans hyw hyl
  let rx := tx_weak / tx_strong
  let ry := ty_weak / ty_strong
  have hrx0 : (0 : F) < rx := div_pos hxw hxs
  have hry0 : (0 : F) < ry := div_pos hyw hys
  have hrx1 : rx < 1 := by
    show tx_weak / tx_strong < 1; rw [div_eq_mul_inv]
    have hm := mul_lt_mul_of_pos_right hxl (inv_pos hxs)
    rw [mul_inv_cancel (ne_of_gt hxs)] at hm
    exact hm
  have hry1 : ry < 1 := by
    show ty_weak / ty_strong < 1; rw [div_eq_mul_inv]
    have hm := mul_lt_mul_of_pos_right hyl (inv_pos hys)
    rw [mul_inv_cancel (ne_of_gt hys)] at hm
    exact hm
  have h_bondX : ∀ x y : Nat, m102_corner2DBondX tx_strong tx_weak (m102_cornerSkin2DMode rx ry v00) x y = 0 := by
    intro x y
    show tx_weak * ((m102_powF rx x * m102_powF ry y) * v00) -
         tx_strong * (((rx * m102_powF rx x) * m102_powF ry y) * v00) = 0
    rw [mul_assoc rx (m102_powF rx x) (m102_powF ry y),
        mul_assoc rx (m102_powF rx x * m102_powF ry y) v00,
        ← mul_assoc tx_strong rx _, mul_div_cancel_left tx_weak (ne_of_gt hxs), sub_self]
  have h_bondY : ∀ x y : Nat, m102_corner2DBondY ty_strong ty_weak (m102_cornerSkin2DMode rx ry v00) x y = 0 := by
    intro x y
    show ty_weak * ((m102_powF rx x * m102_powF ry y) * v00) -
         ty_strong * ((m102_powF rx x * (ry * m102_powF ry y)) * v00) = 0
    have h_sw : (m102_powF rx x * (ry * m102_powF ry y)) * v00 =
                ry * ((m102_powF rx x * m102_powF ry y) * v00) := by
      rw [← mul_assoc (m102_powF rx x) ry (m102_powF ry y), mul_comm (m102_powF rx x) ry,
          mul_assoc ry (m102_powF rx x) (m102_powF ry y), mul_assoc ry _ v00]
    rw [h_sw, ← mul_assoc ty_strong ry _, mul_div_cancel_left ty_weak (ne_of_gt hys), sub_self]
  have hv00_eq : m102_cornerSkin2DMode rx ry v00 0 0 = v00 := by
    show (1 * 1) * v00 = v00; rw [one_mul, one_mul]
  refine ⟨⟨hrx0, hrx1, hry0, hry1⟩, ?_, ⟨hv00_eq, ?_, ?_⟩, ?_⟩
  · intro x y; dsimp only [m102_corner2DNodalKCL]
    have hx_out : (if x + 1 < Nx then m102_corner2DBondX tx_strong tx_weak (m102_cornerSkin2DMode rx ry v00) x y else 0) = 0 := by
      cases (inferInstance : Decidable (x + 1 < Nx)) with
      | isTrue h => rw [if_pos h, h_bondX]
      | isFalse h => exact if_neg h
    have hx_in : (match x with | 0 => (0 : F) | x' + 1 => m102_corner2DBondX tx_strong tx_weak (m102_cornerSkin2DMode rx ry v00) x' y) = 0 := by
      cases x with | zero => rfl | succ x' => exact h_bondX x' y
    have hy_out : (if y + 1 < Ny then m102_corner2DBondY ty_strong ty_weak (m102_cornerSkin2DMode rx ry v00) x y else 0) = 0 := by
      cases (inferInstance : Decidable (y + 1 < Ny)) with
      | isTrue h => rw [if_pos h, h_bondY]
      | isFalse h => exact if_neg h
    have hy_in : (match y with | 0 => (0 : F) | y' + 1 => m102_corner2DBondY ty_strong ty_weak (m102_cornerSkin2DMode rx ry v00) x y') = 0 := by
      cases y with | zero => rfl | succ y' => exact h_bondY x y'
    rw [hx_out, hx_in, hy_out, hy_in, sub_self, add_zero]
  · intro x y; unfold m102_cornerSkin2DMode
    have hx_lt : m102_powF rx (x + 1) < m102_powF rx x :=
      m102_powF_strict_anti hrx0 hrx1 (Nat.le.refl : x + 1 ≤ x + 1)
    have hy_lt : m102_powF ry (y + 1) < m102_powF ry y :=
      m102_powF_strict_anti hry0 hry1 (Nat.le.refl : y + 1 ≤ y + 1)
    exact ⟨mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hx_lt (m102_powF_pos hry0 y)) hv00,
           mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hy_lt (m102_powF_pos hrx0 x)) hv00⟩
  · intro x y h_or
    rw [hv00_eq]
    unfold m102_cornerSkin2DMode
    refine ⟨OrderedField.mul_pos (OrderedField.mul_pos (m102_powF_pos hrx0 x) (m102_powF_pos hry0 y)) hv00, ?_⟩
    have h_ry_le1 : m102_powF ry y ≤ 1 := by
      cases y with
      | zero => exact le_refl 1
      | succ y' => exact le_of_lt (m102_powF_strict_anti hry0 hry1 (Nat.zero_lt_succ y'))
    have h_rx_le1 : m102_powF rx x ≤ 1 := by
      cases x with
      | zero => exact le_refl 1
      | succ x' => exact le_of_lt (m102_powF_strict_anti hrx0 hrx1 (Nat.zero_lt_succ x'))
    cases h_or with
    | inl hx_pos =>
      have h_rx_lt1 : m102_powF rx x < 1 := m102_powF_strict_anti hrx0 hrx1 hx_pos
      have h_p1 := (m102_mul_le_mul_of_nonneg h_ry_le1 (le_of_lt (m102_powF_pos hrx0 x))).1
      rw [mul_one] at h_p1
      cases (le_iff_lt_or_eq _ _).mp h_p1 with
      | inl hlt =>
        have hm := mul_lt_mul_of_pos_right (OrderedField.lt_trans hlt h_rx_lt1) hv00
        rw [one_mul] at hm; exact hm
      | inr heq =>
        rw [heq]
        have hm := mul_lt_mul_of_pos_right h_rx_lt1 hv00
        rw [one_mul] at hm; exact hm
    | inr hy_pos =>
      have h_ry_lt1 : m102_powF ry y < 1 := m102_powF_strict_anti hry0 hry1 hy_pos
      have h_p1 := (m102_mul_le_mul_of_nonneg h_rx_le1 (le_of_lt (m102_powF_pos hry0 y))).2
      rw [one_mul] at h_p1
      cases (le_iff_lt_or_eq _ _).mp h_p1 with
      | inl hlt =>
        have hm := mul_lt_mul_of_pos_right (OrderedField.lt_trans hlt h_ry_lt1) hv00
        rw [one_mul] at hm; exact hm
      | inr heq =>
        rw [heq]
        have hm := mul_lt_mul_of_pos_right h_ry_lt1 hv00
        rw [one_mul] at hm; exact hm
  · have h_fact :
        finSum Nx (fun x => finSum Ny (fun y => m102_cornerSkin2DMode rx ry v00 x.val y.val)) =
        (finSum Nx (fun x => m102_powF rx x.val) * finSum Ny (fun y => m102_powF ry y.val)) * v00 := by
      unfold m102_cornerSkin2DMode
      calc finSum Nx (fun x => finSum Ny (fun y => (m102_powF rx x.val * m102_powF ry y.val) * v00))
        _ = finSum Nx (fun x => finSum Ny (fun y => m102_powF rx x.val * m102_powF ry y.val) * v00) :=
            finSum_congr (fun x => (m102_finSum_mul_right Ny _ v00).symm)
        _ = finSum Nx (fun x => finSum Ny (fun y => m102_powF rx x.val * m102_powF ry y.val)) * v00 :=
            (m102_finSum_mul_right Nx _ v00).symm
        _ = finSum Nx (fun x => m102_powF rx x.val * finSum Ny (fun y => m102_powF ry y.val)) * v00 :=
            congrArg (fun s => s * v00) (finSum_congr (fun x => (mul_finSum Ny (m102_powF rx x.val) _).symm))
        _ = (finSum Nx (fun x => m102_powF rx x.val) * finSum Ny (fun y => m102_powF ry y.val)) * v00 :=
            congrArg (fun s => s * v00) ((m102_finSum_mul_right Nx _ _).symm)
    refine ⟨h_fact, ?_⟩
    rw [h_fact, hv00_eq]
    have hSy_nn : (0 : F) ≤ finSum Ny (fun y => m102_powF ry y.val) :=
      finSum_nonneg Ny _ (fun y => le_of_lt (m102_powF_pos hry0 y.val))
    have hBx := (m102_geometric_finSum_closed_form_and_bound rx Nx).2 hrx0 hrx1
    have hBy := (m102_geometric_finSum_closed_form_and_bound ry Ny).2 hry0 hry1
    have h_step1 := (m102_mul_le_mul_of_nonneg (le_of_lt hBx) hSy_nn).2
    have h_step2 := mul_lt_mul_of_pos_left hBy (inv_pos (sub_pos_of_lt hrx1))
    have h_prod_lt : finSum Nx (fun x => m102_powF rx x.val) * finSum Ny (fun y => m102_powF ry y.val) <
        inv (1 - rx) * inv (1 - ry) := by
      cases (le_iff_lt_or_eq _ _).mp h_step1 with
      | inl hlt => exact OrderedField.lt_trans hlt h_step2
      | inr heq => rw [heq]; exact h_step2
    exact mul_lt_mul_of_pos_right h_prod_lt hv00
/-- Total capacitive electrostatic energy `E_cap(v) = ∑_i (C_i * v_i^2) / 2` of an `N`-node circuit. -/
def m102_capNetworkEnergy {N : Nat} (C v : Fin N → F) : F := finSum N (fun i => (C i * sq (v i)) / 2)
/-- Total harvested load power `P_harvest(v) = ∑_i G_load_i * v_i^2` across sensor/shunt loads. -/
def m102_loadHarvestPower {N : Nat} (G_load v : Fin N → F) : F := finSum N (fun i => G_load i * sq (v i))
/-- Total passive reciprocal mutual-conductance Joule dissipation `∑_{i, j} (G_pass_{ij} * (v_i - v_j)^2) / 2`. -/
def m102_passiveBondOhmicPower {N : Nat} (G_pass : Fin N → Fin N → F) (v : Fin N → F) : F :=
  finSum N (fun i => finSum N (fun j => (G_pass i j * sq (v i - v j)) / 2))
/-- **Symmetric Passive Network Joule Identity**: For any symmetric mutual conductance network `G_pass` (`G_{ij} = G_{ji}`), `∑_i v_i (∑_j G_{ij} (v_i - v_j)) = ∑_{i, j} (G_{ij} (v_i - v_j)^2) / 2 ≥ 0` (when `G_{ij} ≥
    0`). -/
theorem m102_passive_symmetric_ohmic_identity {N : Nat}
    {G_pass : Fin N → Fin N → F} (h_sym : m102_isSymmetricMatrix G_pass) (v : Fin N → F) :
    finSum N (fun i => v i * finSum N (fun j => G_pass i j * (v i - v j))) =
      m102_passiveBondOhmicPower G_pass v ∧
    ((∀ i j : Fin N, (0 : F) ≤ G_pass i j) → (0 : F) ≤ m102_passiveBondOhmicPower G_pass v) := by
  refine ⟨?_, ?_⟩
  · apply eq_of_mul_right_cancel two_ne_zero
    unfold m102_passiveBondOhmicPower
    have h_rhs2 : finSum N (fun i => finSum N (fun j => (G_pass i j * sq (v i - v j)) / 2)) * 2 =
        finSum N (fun i => finSum N (fun j => G_pass i j * sq (v i - v j))) := by
      rw [m102_finSum_mul_right]
      exact finSum_congr (fun i => by
        rw [m102_finSum_mul_right]
        exact finSum_congr (fun j => div_mul_cancel _ two_ne_zero))
    have h_lhs1 : finSum N (fun i => v i * finSum N (fun j => G_pass i j * (v i - v j))) =
        finSum N (fun i => finSum N (fun j => v i * (G_pass i j * (v i - v j)))) :=
      finSum_congr (fun i => mul_finSum N (v i) _)
    have h_lhs_swap : finSum N (fun i => v i * finSum N (fun j => G_pass i j * (v i - v j))) =
        finSum N (fun i => finSum N (fun j => -(v j * (G_pass i j * (v i - v j))))) := by
      calc finSum N (fun j => v j * finSum N (fun i => G_pass j i * (v j - v i)))
        _ = finSum N (fun j => finSum N (fun i => v j * (G_pass j i * (v j - v i)))) :=
            finSum_congr (fun j => mul_finSum N (v j) _)
        _ = finSum N (fun i => finSum N (fun j => v j * (G_pass j i * (v j - v i)))) := finSum_comm N N _
        _ = finSum N (fun i => finSum N (fun j => -(v j * (G_pass i j * (v i - v j))))) :=
            finSum_congr (fun i => finSum_congr (fun j => by
              rw [h_sym j i, ← neg_sub (v i) (v j), mul_neg, mul_neg]))
    have h_both : finSum N (fun i => v i * finSum N (fun j => G_pass i j * (v i - v j))) +
        finSum N (fun i => v i * finSum N (fun j => G_pass i j * (v i - v j))) =
        finSum N (fun i => finSum N (fun j => v i * (G_pass i j * (v i - v j)))) +
        finSum N (fun i => finSum N (fun j => -(v j * (G_pass i j * (v i - v j))))) :=
      (congrArg (fun a => a + finSum N (fun i => v i * finSum N (fun j => G_pass i j * (v i - v j)))) h_lhs1).trans
        (congrArg (fun b => finSum N (fun i => finSum N (fun j => v i * (G_pass i j * (v i - v j)))) + b) h_lhs_swap)
    calc finSum N (fun i => v i * finSum N (fun j => G_pass i j * (v i - v j))) * 2
      _ = finSum N (fun i => v i * finSum N (fun j => G_pass i j * (v i - v j))) +
          finSum N (fun i => v i * finSum N (fun j => G_pass i j * (v i - v j))) := (m102_two_mul_laws _).2
      _ = finSum N (fun i => finSum N (fun j => v i * (G_pass i j * (v i - v j)))) +
          finSum N (fun i => finSum N (fun j => -(v j * (G_pass i j * (v i - v j))))) := h_both
      _ = finSum N (fun i =>
            finSum N (fun j => v i * (G_pass i j * (v i - v j))) +
            finSum N (fun j => -(v j * (G_pass i j * (v i - v j))))) := (finSum_add N _ _).symm
      _ = finSum N (fun i => finSum N (fun j => G_pass i j * sq (v i - v j))) :=
          finSum_congr (fun i => by
            rw [← finSum_add N]
            exact finSum_congr (fun j => by
              rw [← sub_eq_add_neg, ← sub_mul (v i) (v j) (G_pass i j * (v i - v j)),
                  mul_comm (v i - v j) (G_pass i j * (v i - v j)),
                  mul_assoc (G_pass i j) (v i - v j) (v i - v j)]
              rfl))
      _ = finSum N (fun i => finSum N (fun j => (G_pass i j * sq (v i - v j)) / 2)) * 2 := h_rhs2.symm
  · intro h_nn; unfold m102_passiveBondOhmicPower
    exact finSum_nonneg N _ (fun i => finSum_nonneg N _ (fun j => by
      rw [div_eq_mul_inv]
      exact mul_nonneg (mul_nonneg (h_nn i j) (sq_nonneg (v i - v j))) (le_of_lt (inv_pos two_pos))))

/-- **Flagship Theorem 11 (`invented_m102_active_non_hermitian_funnel_power_rail_first_law_balance`)**: Exact First-Law Energy Accounting for Active Non-Hermitian Transconductance Skin Funnels: For any `N`-node active
    op-amp/OTA skin funnel circuit evolving from `v0` to `v1` over step `dt` (`v_mid i = (v1 i + v0 i) / 2`) under nodal KCL `C i * (v1 i - v0 i) + dt * (G_load i * v_mid i + ∑_j G_pass i j * (v_mid i - v_mid j)) = dt *
    i_active i` and active OTA rail accounting `P_DC_rail i = v_mid i * i_active i + Q_stage_internal i`: 1. **Exact Discrete Step First-Law Identity**: `(E_cap(v1) - E_cap(v0)) + dt * (P_harvest + P_ohmic + ∑_i
    Q_stage_internal_i) = dt * ∑_i P_DC_rail_i`; 2. **Zero Perpetual-Motion / No-Free-Lunch Corollary**: In steady state (`v1 = v0`, `0 < dt`) with passive conductances `G_pass ≥ 0` and non-negative transistor stage
    losses `Q_stage_internal ≥ 0`, strictly positive harvested apex load power (`0 < P_harvest`) **forces strictly positive DC supply rail power (`0 < ∑_i P_DC_rail_i`)**! -/
theorem invented_m102_active_non_hermitian_funnel_power_rail_first_law_balance
    {N : Nat} (C G_load v0 v1 i_active Q_stage_internal P_DC_rail : Fin N → F)
    {G_pass : Fin N → Fin N → F} (h_sym : m102_isSymmetricMatrix G_pass)
    (dt : F)
    (h_kcl : ∀ i : Fin N,
      let v_mid := fun k => (v1 k + v0 k) / 2
      C i * (v1 i - v0 i) +
        dt * (G_load i * v_mid i + finSum N (fun j => G_pass i j * (v_mid i - v_mid j))) =
        dt * i_active i)
    (h_rail : ∀ i : Fin N,
      let v_mid := fun k => (v1 k + v0 k) / 2
      P_DC_rail i = v_mid i * i_active i + Q_stage_internal i) :
    let v_mid := fun k => (v1 k + v0 k) / 2
    ((m102_capNetworkEnergy C v1 - m102_capNetworkEnergy C v0) +
       dt * (m102_loadHarvestPower G_load v_mid +
             m102_passiveBondOhmicPower G_pass v_mid +
             finSum N Q_stage_internal) =
       dt * finSum N P_DC_rail) ∧
    (v1 = v0 → (0 : F) < dt →
     (∀ i j : Fin N, (0 : F) ≤ G_pass i j) →
     (∀ i : Fin N, (0 : F) ≤ Q_stage_internal i) →
     (0 : F) < m102_loadHarvestPower G_load v_mid →
     (0 : F) < finSum N P_DC_rail) := by
  let v_mid : Fin N → F := fun k => (v1 k + v0 k) / 2
  have h_ohmic := m102_passive_symmetric_ohmic_identity h_sym v_mid
  have h_cap_diff : m102_capNetworkEnergy C v1 - m102_capNetworkEnergy C v0 =
      finSum N (fun i => (C i * (v1 i - v0 i)) * v_mid i) := by
    unfold m102_capNetworkEnergy
    rw [← finSum_sub N]
    exact finSum_congr (fun i => midpoint_quadratic_diff (C i) (v1 i) (v0 i))
  have h_node_work : ∀ i : Fin N,
        (C i * (v1 i - v0 i)) * v_mid i +
        dt * (G_load i * sq (v_mid i) +
              v_mid i * finSum N (fun j => G_pass i j * (v_mid i - v_mid j)) +
              Q_stage_internal i) =
        dt * P_DC_rail i := by
    intro i
    have hk := congrArg (fun z => z * v_mid i) (h_kcl i)
    dsimp only at hk
    have h_lhs_k : (C i * (v1 i - v0 i) +
          dt * (G_load i * v_mid i + finSum N (fun j => G_pass i j * (v_mid i - v_mid j)))) * v_mid i =
        (C i * (v1 i - v0 i)) * v_mid i +
          dt * (G_load i * sq (v_mid i) +
                v_mid i * finSum N (fun j => G_pass i j * (v_mid i - v_mid j))) := by
      rw [add_mul, mul_assoc dt _ (v_mid i), add_mul (G_load i * v_mid i) _ (v_mid i),
          mul_assoc (G_load i) (v_mid i) (v_mid i),
          mul_comm (finSum N (fun j => G_pass i j * (v_mid i - v_mid j))) (v_mid i)]
      rfl
    have h_rhs_k : (dt * i_active i) * v_mid i = dt * (v_mid i * i_active i) := by
      rw [mul_assoc, mul_comm (i_active i) (v_mid i)]
    rw [h_lhs_k, h_rhs_k] at hk
    calc (C i * (v1 i - v0 i)) * v_mid i +
           dt * (G_load i * sq (v_mid i) +
                 v_mid i * finSum N (fun j => G_pass i j * (v_mid i - v_mid j)) +
                 Q_stage_internal i)
      _ = ((C i * (v1 i - v0 i)) * v_mid i +
             dt * (G_load i * sq (v_mid i) +
                   v_mid i * finSum N (fun j => G_pass i j * (v_mid i - v_mid j)))) +
          dt * Q_stage_internal i := by rw [mul_add dt _ (Q_stage_internal i), ← add_assoc]
      _ = dt * (v_mid i * i_active i) + dt * Q_stage_internal i := by rw [hk]
      _ = dt * (v_mid i * i_active i + Q_stage_internal i) := (mul_add dt _ _).symm
      _ = dt * P_DC_rail i := by rw [← h_rail i]
  have h_first_law : (m102_capNetworkEnergy C v1 - m102_capNetworkEnergy C v0) +
        dt * (m102_loadHarvestPower G_load v_mid +
              m102_passiveBondOhmicPower G_pass v_mid +
              finSum N Q_stage_internal) =
      dt * finSum N P_DC_rail := by
    rw [h_cap_diff, ← h_ohmic.1]
    unfold m102_loadHarvestPower
    calc finSum N (fun i => (C i * (v1 i - v0 i)) * v_mid i) +
           dt * (finSum N (fun i => G_load i * sq (v_mid i)) +
                 finSum N (fun i => v_mid i * finSum N (fun j => G_pass i j * (v_mid i - v_mid j))) +
                 finSum N Q_stage_internal)
      _ = finSum N (fun i => (C i * (v1 i - v0 i)) * v_mid i) +
           dt * finSum N (fun i =>
             G_load i * sq (v_mid i) +
             v_mid i * finSum N (fun j => G_pass i j * (v_mid i - v_mid j)) +
             Q_stage_internal i) := by rw [← finSum_add N, ← finSum_add N]
      _ = finSum N (fun i =>
            (C i * (v1 i - v0 i)) * v_mid i +
            dt * (G_load i * sq (v_mid i) +
                  v_mid i * finSum N (fun j => G_pass i j * (v_mid i - v_mid j)) +
                  Q_stage_internal i)) := by rw [mul_finSum N dt _, ← finSum_add N]
      _ = finSum N (fun i => dt * P_DC_rail i) := finSum_congr h_node_work
      _ = dt * finSum N P_DC_rail := (mul_finSum N dt P_DC_rail).symm
  refine ⟨h_first_law, ?_⟩
  intro hv_eq hdt_pos hG_nn hQ_nn hP_pos
  have h_cap_z : m102_capNetworkEnergy C v1 - m102_capNetworkEnergy C v0 = 0 := by
    rw [hv_eq, sub_self]
  have h_ss := h_first_law
  rw [h_cap_z, zero_add] at h_ss
  have h_eq_p : m102_loadHarvestPower G_load v_mid +
        m102_passiveBondOhmicPower G_pass v_mid +
        finSum N Q_stage_internal =
      finSum N P_DC_rail := by
    apply eq_of_mul_right_cancel (ne_of_gt hdt_pos)
    rw [mul_comm _ dt, mul_comm (finSum N P_DC_rail) dt]
    exact h_ss
  rw [← h_eq_p, add_assoc]
  exact add_pos_of_pos_of_nonneg hP_pos
    (add_nonneg (h_ohmic.2 hG_nn) (finSum_nonneg N Q_stage_internal hQ_nn))

/-! ### Part 7: Concrete Rational Witness (`L`-Shaped Corner-Bypass, `2 * g` Domain Wall, & `16×` / `256×` Funnel) -/

/-- **Flagship Theorem 12 (`invented_m102_concrete_l_shaped_corner_bypass_and_16x_funnel_rational_witness`)**: Concrete End-to-End Rational Witness (`g = 3`, `t_strong = 2, t_weak = 1, r = 1/2, K = 4, v_apex = 16`): 1.
    **Full `2 × 2` Chiral Grid (`g = 3`)**: `100%` bulk cancellation (`e2 = e3 = e8 = e9 = 0`), magnitude-`3` clockwise perimeter circulation, and `divergence = 0` at all `9` vertices; 2. **`L`-Notch Missing-Corner
    Defect (`(3, 3, 0, 3)`)**: zero bulk leakage (`e2 = 0, e8 = 0`), dead excised corner (`e5 = 0, e11 = 0`), seamless `L`-detour (`e9 = -3` down `7 → 4`, `e3 = 3` right `4 → 5`), and `100%` current continuity
    (`divergence = 0` at all `9` vertices); 3. **Chern `+3 / -3` Domain-Wall Highway (`(3, -3, -3, 3)`)**: interior seam carries constructive `2 * 3 = 3 + 3` (`6`) one-way current (`e2 = 2 * 3, e3 = 3 + 3`) while `e8 =
    0, e9 = 0` and `divergence = 0`; 4. **`9`-Node (`K = 4, r = 1/2, v_apex = 16`) Signal Funnel**: exact `KCL = 0` at all `9` nodes, boundary voltages `v(0) = 1, v(8) = 1`, interior apex `v(4) = 16` (`4 * 4`), **`16×`
    voltage gain** (`v(4) / v(0) = 4 * 4`), and **`256×` power density concentration** (`sq (v 4) / sq (v 0) = (4 * 4) * (4 * 4)`). -/
theorem invented_m102_concrete_l_shaped_corner_bypass_and_16x_funnel_rational_witness : let g3 : F := 3
    let i_full := m102_grid2x2EdgeCurrent g3 g3 g3 g3
    let i_L    := m102_grid2x2EdgeCurrent g3 g3 0 g3
    let i_dw   := m102_grid2x2EdgeCurrent g3 (-g3) (-g3) g3
    let v_fun  := m102_funnelProfile 4 ((1 : F) / 2) ((4 : F) * 4)
    ((i_full ⟨2, by decide⟩ = 0 ∧ i_full ⟨3, by decide⟩ = 0 ∧
      i_full ⟨8, by decide⟩ = 0 ∧ i_full ⟨9, by decide⟩ = 0 ∧
      i_full ⟨6, by decide⟩ = 3 ∧ i_full ⟨4, by decide⟩ = 3 ∧
      i_full ⟨10, by decide⟩ = -(3 : F) ∧ i_full ⟨0, by decide⟩ = -(3 : F)) ∧
     (∀ v : Fin 9, divergence m102_grid2x2Graph i_full v = 0)) ∧
    ((i_L ⟨2, by decide⟩ = 0 ∧ i_L ⟨8, by decide⟩ = 0 ∧
      i_L ⟨5, by decide⟩ = 0 ∧ i_L ⟨11, by decide⟩ = 0 ∧
      i_L ⟨9, by decide⟩ = -(3 : F) ∧ i_L ⟨3, by decide⟩ = 3) ∧
     (∀ v : Fin 9, divergence m102_grid2x2Graph i_L v = 0)) ∧
    ((i_dw ⟨2, by decide⟩ = (2 : F) * 3 ∧ i_dw ⟨3, by decide⟩ = (3 : F) + 3 ∧
      i_dw ⟨8, by decide⟩ = 0 ∧ i_dw ⟨9, by decide⟩ = 0) ∧
     (∀ v : Fin 9, divergence m102_grid2x2Graph i_dw v = 0)) ∧
    ((∀ k : Fin 9, m102_funnelNodalKCL 4 2 1 v_fun k = 0) ∧
     v_fun 4 = (4 : F) * 4 ∧ v_fun 0 = 1 ∧ v_fun 8 = 1 ∧
     v_fun 0 < v_fun 1 ∧ v_fun 1 < v_fun 2 ∧ v_fun 2 < v_fun 3 ∧ v_fun 3 < v_fun 4 ∧
     v_fun 4 / v_fun 0 = (4 : F) * 4 ∧
     sq (v_fun 4) / sq (v_fun 0) = ((4 : F) * 4) * ((4 : F) * 4)) := by
  have h16_pos : (0 : F) < (4 : F) * 4 := OrderedField.mul_pos four_pos four_pos
  have h16_ne : (4 : F) * 4 ≠ 0 := ne_of_gt h16_pos
  have h_id := m102_pow2_four_and_half_four_identities (F := F)
  have h_fun := invented_m102_non_hermitian_topological_funnel_universal_interior_harvesting
    4 (OrderedField.zero_lt_one (F := F)) h_id.2.2.1 h16_pos
  have h_gain := invented_m102_exponential_funnel_concentration_gain_over_uniform_chain h16_ne
  have h_0m3 : (0 : F) - 3 = -3 := by rw [sub_eq_add_neg, zero_add]
  have h_dw2 : (3 : F) - (-3) = (2 : F) * 3 := by rw [sub_eq_add_neg, neg_neg, ← (m102_two_mul_laws (3 : F)).1]
  have h_dw_add : (3 : F) - (-3) = (3 : F) + 3 := by rw [sub_eq_add_neg, neg_neg]
  have hv0 : m102_funnelProfile 4 ((1 : F) / 2) ((4 : F) * 4) 0 = 1 := h_id.2.1
  have hv8 : m102_funnelProfile 4 ((1 : F) / 2) ((4 : F) * 4) 8 = 1 := h_id.2.1
  refine ⟨⟨⟨sub_self 3, sub_self 3, sub_self 3, sub_self 3, rfl, rfl, rfl, rfl⟩,
           m102_grid2x2_divergence_zero 3 3 3 3⟩,
          ⟨⟨sub_self 3, sub_self 3, rfl, neg_zero, h_0m3, sub_zero 3⟩,
           m102_grid2x2_divergence_zero 3 3 0 3⟩,
          ⟨⟨h_dw2, h_dw_add, sub_self 3, sub_self (-3)⟩,
           m102_grid2x2_divergence_zero 3 (-3) (-3) 3⟩,
          ⟨h_fun.2.1, h_fun.2.2.1.1, hv0, hv8,
           (h_fun.2.2.2 3).1, (h_fun.2.2.2 2).1, (h_fun.2.2.2 1).1, (h_fun.2.2.2 0).1,
           h_gain.2.2.1.2.1, h_gain.2.2.2.1⟩⟩

end NonHermitianTopologicalChernHofstadterAndSkinFunnelCircuitLatticesModule
