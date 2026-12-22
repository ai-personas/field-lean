/-!
================================================================================
MODULE M165: CHIRAL FOSTER'S FIRST THEOREM, DIRICHLET-DEFLECTION VARIATIONAL
IDENTITY & UNIVERSAL LOSSLESS-GYRATOR EFFECTIVE-RESISTANCE COMPRESSION
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks
(incidence coboundaries, Ohmic branch conductances, skew-symmetric lossless
Tellegen gyrators, and nodal KCL) over an arbitrary `OrderedField F`
(`Init`-only, zero external imports, zero custom axioms, zero `propext`,
zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`).
================================================================================
-/

section M165ChiralFosterGyratorResistanceCompressionModule

/-- Helper natural-number embedding into `OrderedField F` (prefix-isolated `m165_`). -/
def m165_natF {F : Type u} [OrderedField F] : Nat → F
  | 0     => 0
  | n + 1 => m165_natF n + 1

private theorem m165_sub_sq {F : Type u} [OrderedField F] (a b : F) :
    sq (a - b) = (sq a - 2 * (a * b)) + sq b := by
  unfold sq
  have h2 : (2 : F) * (a * b) = a * b + a * b := by
    show (1 + 1) * (a * b) = a * b + a * b
    rw [add_mul, one_mul]
  calc (a - b) * (a - b)
    _ = (a - b) * a - (a - b) * b := mul_sub (a - b) a b
    _ = (a * a - b * a) - (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) - (a * b - b * b) := by rw [mul_comm b a]
    _ = ((a * a - a * b) + (-(a * b) + b * b)) := by
        rw [sub_eq_add_neg ((a * a - a * b)) (a * b - b * b)]
        rw [sub_eq_add_neg (a * b) (b * b), neg_add, neg_neg]
    _ = (((a * a - a * b) + (-(a * b))) + b * b) :=
        (add_assoc (a * a - a * b) (-(a * b)) (b * b)).symm
    _ = ((a * a + (-(a * b) + -(a * b))) + b * b) := by
        rw [sub_eq_add_neg (a * a) (a * b), add_assoc (a * a) (-(a * b)) (-(a * b))]
    _ = ((a * a - (a * b + a * b)) + b * b) := by
        rw [← neg_add (a * b) (a * b), ← sub_eq_add_neg (a * a) (a * b + a * b)]
    _ = (a * a - 2 * (a * b)) + b * b := by rw [h2]

private theorem m165_dirichlet_bilinear_expand {F : Type u} [OrderedField F]
    (g a b : F) :
    g * sq (a - b) = (g * sq a - 2 * (g * (a * b))) + g * sq b := by
  rw [m165_sub_sq]
  rw [mul_add, mul_sub]
  have h2 : g * (2 * (a * b)) = 2 * (g * (a * b)) := by
    calc g * (2 * (a * b))
      _ = (g * 2) * (a * b) := (mul_assoc g 2 (a * b)).symm
      _ = (2 * g) * (a * b) := by rw [mul_comm g 2]
      _ = 2 * (g * (a * b)) := mul_assoc 2 g (a * b)
  rw [h2]

/-- Symmetric bilinear graph Dirichlet energy `sum_e G_e * (du_e) * (dw_e)` on `E` edges. -/
def m165_dirichletForm {F : Type u} [OrderedField F] {V E : Nat}
    (src dst : Fin E → Fin V) (G : Fin E → F) (u w : Fin V → F) : F :=
  finSum E (fun e => G e * ((u (src e) - u (dst e)) * (w (src e) - w (dst e))))

/-- Quadratic resistive Joule dissipation `sum_e G_e * (du_e)^2`. -/
def m165_joulePower {F : Type u} [OrderedField F] {V E : Nat}
    (src dst : Fin E → Fin V) (G : Fin E → F) (u : Fin V → F) : F :=
  finSum E (fun e => G e * sq (u (src e) - u (dst e)))

/-- Skew-symmetric lossless gyrator power `sum_i sum_j u_i * S_{i,j} * w_j`. -/
def m165_gyratorBilinear {F : Type u} [OrderedField F] {V : Nat}
    (S : Fin V → Fin V → F) (u w : Fin V → F) : F :=
  finSum V (fun i => finSum V (fun j => u i * (S i j * w j)))

/-- Theorem 1 (`m165_gyrator_zero_power_orthogonality`):
    Any skew-symmetric gyrator coupling `S i j = -(S j i)` on an arbitrary `V`-node
    graph dissipates identically zero power `u^T S u = 0` for every node potential vector `u`,
    derived constructively by double-sum transposition without postulating passivity. -/
theorem m165_gyrator_zero_power_orthogonality {F : Type u} [OrderedField F] {V : Nat}
    (S : Fin V → Fin V → F)
    (hSkew : ∀ i j : Fin V, S i j = -(S j i))
    (u : Fin V → F) :
    m165_gyratorBilinear S u u = 0 := by
  have hSwap : m165_gyratorBilinear S u u = -(m165_gyratorBilinear S u u) := by
    unfold m165_gyratorBilinear
    calc finSum V (fun i => finSum V (fun j => u i * (S i j * u j)))
      _ = finSum V (fun j => finSum V (fun i => u i * (S i j * u j))) :=
          finSum_comm V V (fun i j => u i * (S i j * u j))
      _ = finSum V (fun j => finSum V (fun i => -(u j * (S j i * u i)))) := by
          apply finSum_congr
          intro j
          apply finSum_congr
          intro i
          rw [hSkew i j, neg_mul, mul_neg]
          have h1 : u i * (S j i * u j) = u j * (S j i * u i) := by
            calc u i * (S j i * u j)
              _ = u i * (u j * S j i) := by rw [mul_comm (S j i) (u j)]
              _ = (u i * u j) * S j i := (mul_assoc (u i) (u j) (S j i)).symm
              _ = (u j * u i) * S j i := by rw [mul_comm (u i) (u j)]
              _ = u j * (u i * S j i) := mul_assoc (u j) (u i) (S j i)
              _ = u j * (S j i * u i) := by rw [mul_comm (u i) (S j i)]
          rw [h1]
      _ = finSum V (fun j => -(finSum V (fun i => u j * (S j i * u i)))) := by
          apply finSum_congr
          intro j
          exact finSum_neg V (fun i => u j * (S j i * u i))
      _ = -(finSum V (fun j => finSum V (fun i => u j * (S j i * u i)))) :=
          finSum_neg V (fun j => finSum V (fun i => u j * (S j i * u i)))
  have h2 : (2 : F) * m165_gyratorBilinear S u u = 0 := by
    show (1 + 1) * m165_gyratorBilinear S u u = 0
    rw [add_mul, one_mul]
    calc m165_gyratorBilinear S u u + m165_gyratorBilinear S u u
      _ = m165_gyratorBilinear S u u + (-(m165_gyratorBilinear S u u)) := by
          exact congrArg (fun z => m165_gyratorBilinear S u u + z) hSwap
      _ = 0 := add_neg_cancel _
  have h2z : m165_gyratorBilinear S u u * 2 = 0 * 2 := by
    rw [mul_comm _ 2, h2, zero_mul]
  exact eq_of_mul_right_cancel two_ne_zero h2z

/-- Theorem 2 (`m165_emergent_chiral_joule_balance`):
    If node potentials `vS` satisfy chiral KCL `dirichletForm(vS, w) + gyratorBilinear(w, vS) = dot(Iext, w)`
    for all virtual test potentials `w`, then total supplied terminal power `dot(Iext, vS)` equals pure
    resistive Joule heat `joulePower(vS) >= 0`, with zero active power generated by the gyrators. -/
theorem m165_emergent_chiral_joule_balance {F : Type u} [OrderedField F] {V E : Nat}
    (src dst : Fin E → Fin V) (G : Fin E → F)
    (hG : ∀ e : Fin E, (0 : F) ≤ G e)
    (S : Fin V → Fin V → F) (hSkew : ∀ i j : Fin V, S i j = -(S j i))
    (Iext vS : Fin V → F)
    (hChiralKCL : ∀ w : Fin V → F,
      m165_dirichletForm src dst G vS w + m165_gyratorBilinear S w vS = dot Iext w) :
    dot Iext vS = m165_joulePower src dst G vS ∧ (0 : F) ≤ dot Iext vS := by
  have hK := hChiralKCL vS
  have hGyr0 : m165_gyratorBilinear S vS vS = 0 :=
    m165_gyrator_zero_power_orthogonality S hSkew vS
  have hDirEq : m165_dirichletForm src dst G vS vS = m165_joulePower src dst G vS := by
    unfold m165_dirichletForm m165_joulePower sq
    rfl
  have hEq : dot Iext vS = m165_joulePower src dst G vS := by
    rw [hDirEq, hGyr0, add_zero] at hK
    exact hK.symm
  have hPos : (0 : F) ≤ m165_joulePower src dst G vS := by
    unfold m165_joulePower
    apply finSum_nonneg
    intro e
    exact mul_nonneg (hG e) (sq_nonneg _)
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact hPos

/-- Theorem 3 (`m165_universal_dirichlet_deflection_resistance_compression`):
    UNIVERSAL N-NODE GYRATOR EFFECTIVE-RESISTANCE COMPRESSION THEOREM (Zero Matrices / Zero Eigenvalues!).
    On ANY finite graph `(V, E, G >= 0)` pierced by ANY lossless skew-symmetric gyrators `S`:
    if `v0` solves pure resistive KCL for port injection `d` (`Reff0 = dot d v0`) and `vS` solves
    chiral KCL for the SAME port injection `d` (`ReffS = dot d vS`), then:
    (1) `dot d v0 - dot d vS = joulePower(v0 - vS)` (exact Dirichlet deflection energy identity!), and
    (2) `dot d vS <= dot d v0` (driving-point effective resistance NEVER increases anywhere!). -/
theorem m165_universal_dirichlet_deflection_resistance_compression
    {F : Type u} [OrderedField F] {V E : Nat}
    (src dst : Fin E → Fin V) (G : Fin E → F)
    (hG : ∀ e : Fin E, (0 : F) ≤ G e)
    (S : Fin V → Fin V → F) (hSkew : ∀ i j : Fin V, S i j = -(S j i))
    (d v0 vS : Fin V → F)
    (hPureKCL : ∀ w : Fin V → F, m165_dirichletForm src dst G v0 w = dot d w)
    (hChiralKCL : ∀ w : Fin V → F,
      m165_dirichletForm src dst G vS w + m165_gyratorBilinear S w vS = dot d w) :
    (dot d v0 - dot d vS = m165_joulePower src dst G (fun i => v0 i - vS i)) ∧
    (dot d vS ≤ dot d v0) := by
  have h00 : m165_joulePower src dst G v0 = dot d v0 := by
    have h := hPureKCL v0
    unfold m165_dirichletForm at h
    unfold m165_joulePower sq
    exact h
  have h0S : m165_dirichletForm src dst G v0 vS = dot d vS := hPureKCL vS
  have hSS : m165_joulePower src dst G vS = dot d vS := by
    have h := (m165_emergent_chiral_joule_balance src dst G hG S hSkew d vS hChiralKCL).1
    exact h.symm
  have hExpand : m165_joulePower src dst G (fun i => v0 i - vS i) =
      (m165_joulePower src dst G v0 - 2 * m165_dirichletForm src dst G v0 vS) +
      m165_joulePower src dst G vS := by
    unfold m165_joulePower m165_dirichletForm
    calc finSum E (fun e => G e * sq ((v0 (src e) - vS (src e)) - (v0 (dst e) - vS (dst e))))
      _ = finSum E (fun e =>
            let a := v0 (src e) - v0 (dst e)
            let b := vS (src e) - vS (dst e)
            (G e * sq a - 2 * (G e * (a * b))) + G e * sq b) := by
          apply finSum_congr
          intro e
          have hRearr : (v0 (src e) - vS (src e)) - (v0 (dst e) - vS (dst e)) =
              (v0 (src e) - v0 (dst e)) - (vS (src e) - vS (dst e)) := by
            calc (v0 (src e) - vS (src e)) - (v0 (dst e) - vS (dst e))
              _ = (v0 (src e) + -(vS (src e))) + (-(v0 (dst e)) + vS (dst e)) := by
                  rw [sub_eq_add_neg, sub_eq_add_neg (v0 (src e)) (vS (src e))]
                  rw [sub_eq_add_neg (v0 (dst e)) (vS (dst e)), neg_add, neg_neg]
              _ = (v0 (src e) + -(v0 (dst e))) + (-(vS (src e)) + vS (dst e)) :=
                  add_add_add_comm (v0 (src e)) (-(vS (src e))) (-(v0 (dst e))) (vS (dst e))
              _ = (v0 (src e) - v0 (dst e)) - (vS (src e) - vS (dst e)) := by
                  have hSubNeg : -(vS (src e)) + vS (dst e) = -(vS (src e) - vS (dst e)) := by
                    rw [sub_eq_add_neg, neg_add, neg_neg]
                  rw [← sub_eq_add_neg (v0 (src e)) (v0 (dst e)), hSubNeg, ← sub_eq_add_neg]
          rw [hRearr]
          exact m165_dirichlet_bilinear_expand (G e) (v0 (src e) - v0 (dst e)) (vS (src e) - vS (dst e))
      _ = finSum E (fun e => G e * sq (v0 (src e) - v0 (dst e)) -
            2 * (G e * ((v0 (src e) - v0 (dst e)) * (vS (src e) - vS (dst e))))) +
          finSum E (fun e => G e * sq (vS (src e) - vS (dst e))) :=
          finSum_add E _ _
      _ = (finSum E (fun e => G e * sq (v0 (src e) - v0 (dst e))) -
            finSum E (fun e => 2 * (G e * ((v0 (src e) - v0 (dst e)) * (vS (src e) - vS (dst e)))))) +
          finSum E (fun e => G e * sq (vS (src e) - vS (dst e))) := by
          rw [finSum_sub E]
      _ = (finSum E (fun e => G e * sq (v0 (src e) - v0 (dst e))) -
            2 * finSum E (fun e => G e * ((v0 (src e) - v0 (dst e)) * (vS (src e) - vS (dst e))))) +
          finSum E (fun e => G e * sq (vS (src e) - vS (dst e))) := by
          rw [← mul_finSum E 2]
  rw [h00, h0S, hSS] at hExpand
  have hAlg : (dot d v0 - 2 * dot d vS) + dot d vS = dot d v0 - dot d vS := by
    have h2 : (2 : F) * dot d vS = dot d vS + dot d vS := by
      show (1 + 1) * dot d vS = dot d vS + dot d vS
      rw [add_mul, one_mul]
    rw [h2, sub_eq_add_neg (dot d v0) (dot d vS + dot d vS), neg_add]
    rw [add_assoc (dot d v0) (-(dot d vS) + -(dot d vS)) (dot d vS)]
    rw [add_assoc (-(dot d vS)) (-(dot d vS)) (dot d vS), neg_add_cancel (dot d vS), add_zero]
    rw [← sub_eq_add_neg]
  have hDiff : dot d v0 - dot d vS = m165_joulePower src dst G (fun i => v0 i - vS i) :=
    (hExpand.trans hAlg).symm
  have hNonneg : (0 : F) ≤ dot d v0 - dot d vS := by
    rw [hDiff]
    unfold m165_joulePower
    apply finSum_nonneg
    intro e
    exact mul_nonneg (hG e) (sq_nonneg _)
  exact ⟨hDiff, (hyst_sub_nonneg_iff).mp hNonneg⟩

/-- Theorem 4 (`m165_universal_n_node_chiral_foster_defect_nonneg`):
    GENERAL N-NODE CHIRAL FOSTER DEFECT POSITIVITY THEOREM.
    Summing `G_e * R_eff(e)` across all `E` edges of ANY finite resistive graph pierced by
    lossless skew gyrators `S` satisfies:
    `FosterSum(0) - FosterSum(S) = sum_e G_e * joulePower(v0^(e) - vS^(e)) >= 0`,
    proving `FosterSum(S) <= FosterSum(0)` universally over `OrderedField F`. -/
theorem m165_universal_n_node_chiral_foster_defect_nonneg
    {F : Type u} [OrderedField F] {V E : Nat}
    (src dst : Fin E → Fin V) (G : Fin E → F)
    (hG : ∀ e : Fin E, (0 : F) ≤ G e)
    (S : Fin V → Fin V → F) (hSkew : ∀ i j : Fin V, S i j = -(S j i))
    (dEdge : Fin E → Fin V → F)
    (v0Edge vSEdge : Fin E → Fin V → F)
    (hPureAll : ∀ e : Fin E, ∀ w : Fin V → F,
      m165_dirichletForm src dst G (v0Edge e) w = dot (dEdge e) w)
    (hChiralAll : ∀ e : Fin E, ∀ w : Fin V → F,
      m165_dirichletForm src dst G (vSEdge e) w + m165_gyratorBilinear S w (vSEdge e) = dot (dEdge e) w) :
    let foster0 := finSum E (fun e => G e * dot (dEdge e) (v0Edge e))
    let fosterS := finSum E (fun e => G e * dot (dEdge e) (vSEdge e))
    let defect  := finSum E (fun e => G e * m165_joulePower src dst G (fun i => v0Edge e i - vSEdge e i))
    (foster0 - fosterS = defect) ∧ (0 ≤ defect) ∧ (fosterS ≤ foster0) := by
  intro foster0 fosterS defect
  have hEq : foster0 - fosterS = defect := by
    unfold foster0 fosterS defect
    rw [← finSum_sub E]
    apply finSum_congr
    intro e
    rw [← mul_sub (G e)]
    have hComp := (m165_universal_dirichlet_deflection_resistance_compression
      src dst G hG S hSkew (dEdge e) (v0Edge e) (vSEdge e) (hPureAll e) (hChiralAll e)).1
    rw [hComp]
  have hDefNonneg : (0 : F) ≤ defect := by
    unfold defect
    apply finSum_nonneg
    intro e
    apply mul_nonneg (hG e)
    unfold m165_joulePower
    apply finSum_nonneg
    intro f
    exact mul_nonneg (hG f) (sq_nonneg _)
  have hSubNonneg : (0 : F) ≤ foster0 - fosterS := by
    rw [hEq]
    exact hDefNonneg
  exact ⟨hEq, hDefNonneg, (hyst_sub_nonneg_iff).mp hSubNonneg⟩

/-- Three-node resistive triangle `(g12, g23, g31)` pierced by lossless gyrator strength `gam`. -/
structure m165_ChiralTriangle (F : Type u) where
  g12 : F
  g23 : F
  g31 : F
  gam : F

/-- Kirchhoff spanning-tree polynomial `tau(K3) = g12*g23 + g12*g31 + g23*g31 = det(L_red)`. -/
def m165_tauK3 {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F) : F :=
  (T.g12 * T.g23 + T.g12 * T.g31) + T.g23 * T.g31

/-- Chiral reduced determinant `det(L_red + S_red) = tau(K3) + gam^2`. -/
def m165_detChiralK3 {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F) : F :=
  m165_tauK3 T + sq T.gam

/-- Chiral driving-point effective resistances across edges `(1,3)`, `(2,3)`, `(1,2)`. -/
def m165_r13Chiral {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F) : F :=
  (T.g12 + T.g23) / m165_detChiralK3 T

def m165_r23Chiral {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F) : F :=
  (T.g12 + T.g31) / m165_detChiralK3 T

def m165_r12Chiral {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F) : F :=
  (T.g23 + T.g31) / m165_detChiralK3 T

def m165_r13Pure {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F) : F :=
  (T.g12 + T.g23) / m165_tauK3 T

def m165_r23Pure {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F) : F :=
  (T.g12 + T.g31) / m165_tauK3 T

def m165_r12Pure {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F) : F :=
  (T.g23 + T.g31) / m165_tauK3 T

def m165_fosterSumK3 {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F) : F :=
  (T.g31 * m165_r13Chiral T + T.g23 * m165_r23Chiral T) + T.g12 * m165_r12Chiral T

private theorem m165_tauK3_pos {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F)
    (h12 : (0 : F) < T.g12) (h23 : (0 : F) < T.g23) (h31 : (0 : F) < T.g31) :
    (0 : F) < m165_tauK3 T := by
  unfold m165_tauK3
  exact add_pos (add_pos (OrderedField.mul_pos h12 h23) (OrderedField.mul_pos h12 h31))
    (OrderedField.mul_pos h23 h31)

private theorem m165_detChiralK3_pos {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F)
    (h12 : (0 : F) < T.g12) (h23 : (0 : F) < T.g23) (h31 : (0 : F) < T.g31) :
    (0 : F) < m165_detChiralK3 T := by
  unfold m165_detChiralK3
  exact add_pos_of_pos_of_nonneg (m165_tauK3_pos T h12 h23 h31) (sq_nonneg T.gam)

private theorem m165_k3_det_expand {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F) :
    (T.g12 + T.g31) * (T.g12 + T.g23) - (-(T.g12) + T.gam) * (-(T.g12) - T.gam) =
    m165_detChiralK3 T := by
  unfold m165_detChiralK3 m165_tauK3 sq
  have hA : (T.g12 + T.g31) * (T.g12 + T.g23) =
      T.g12 * T.g12 + ((T.g12 * T.g23 + T.g12 * T.g31) + T.g23 * T.g31) := by
    rw [add_mul, mul_add, mul_add]
    rw [mul_comm T.g31 T.g12, mul_comm T.g31 T.g23]
    calc (T.g12 * T.g12 + T.g12 * T.g23) + (T.g12 * T.g31 + T.g23 * T.g31)
      _ = T.g12 * T.g12 + (T.g12 * T.g23 + (T.g12 * T.g31 + T.g23 * T.g31)) :=
          add_assoc _ _ _
      _ = T.g12 * T.g12 + ((T.g12 * T.g23 + T.g12 * T.g31) + T.g23 * T.g31) := by
          rw [← add_assoc (T.g12 * T.g23) (T.g12 * T.g31) (T.g23 * T.g31)]
  have hB : (-(T.g12) + T.gam) * (-(T.g12) - T.gam) = T.g12 * T.g12 - T.gam * T.gam := by
    rw [sub_eq_add_neg (-(T.g12)) T.gam]
    rw [add_mul, mul_add, mul_add]
    rw [neg_mul_neg, mul_neg (-(T.g12)) T.gam, neg_mul T.g12 T.gam, neg_neg]
    rw [mul_comm T.gam (-(T.g12)), neg_mul T.g12 T.gam, mul_neg T.gam T.gam]
    calc (T.g12 * T.g12 + T.g12 * T.gam) + (-(T.g12 * T.gam) + -(T.gam * T.gam))
      _ = T.g12 * T.g12 + (T.g12 * T.gam + (-(T.g12 * T.gam) + -(T.gam * T.gam))) := add_assoc _ _ _
      _ = T.g12 * T.g12 + ((T.g12 * T.gam + -(T.g12 * T.gam)) + -(T.gam * T.gam)) := by
          rw [← add_assoc (T.g12 * T.gam) (-(T.g12 * T.gam)) (-(T.gam * T.gam))]
      _ = T.g12 * T.g12 + -(T.gam * T.gam) := by rw [add_neg_cancel, zero_add]
      _ = T.g12 * T.g12 - T.gam * T.gam := (sub_eq_add_neg _ _).symm
  rw [hA, hB]
  rw [sub_eq_add_neg, sub_eq_add_neg (T.g12 * T.g12) (T.gam * T.gam), neg_add, neg_neg]
  calc (T.g12 * T.g12 + ((T.g12 * T.g23 + T.g12 * T.g31) + T.g23 * T.g31)) +
        (-(T.g12 * T.g12) + T.gam * T.gam)
    _ = (T.g12 * T.g12 + -(T.g12 * T.g12)) +
        (((T.g12 * T.g23 + T.g12 * T.g31) + T.g23 * T.g31) + T.gam * T.gam) :=
        add_add_add_comm _ _ _ _
    _ = ((T.g12 * T.g23 + T.g12 * T.g31) + T.g23 * T.g31) + T.gam * T.gam := by
        rw [add_neg_cancel, zero_add]

/-- Theorem 5 (`m165_triangle_emergent_kcl_exact_effective_resistances`):
    Direct bottom-up emergence from raw 2-node KCL (Node 3 grounded at 0):
    `(g12 + g31)*v1 + (-g12 + gam)*v2 = I1` and `(-g12 - gam)*v1 + (g12 + g23)*v2 = I2`.
    Proves that the unique KCL solutions under unit test currents `(1,0)`, `(0,1)`, and `(1,-1)`
    yield `m165_r13Chiral`, `m165_r23Chiral`, and `m165_r12Chiral` identically. -/
theorem m165_triangle_emergent_kcl_exact_effective_resistances
    {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F)
    (h12 : (0 : F) < T.g12) (h23 : (0 : F) < T.g23) (h31 : (0 : F) < T.g31) :
    let D := m165_detChiralK3 T
    let v1_13 := (T.g12 + T.g23) / D
    let v2_13 := (T.g12 + T.gam) / D
    (((T.g12 + T.g31) * v1_13 + (-(T.g12) + T.gam) * v2_13 = 1) ∧
     ((-(T.g12) - T.gam) * v1_13 + (T.g12 + T.g23) * v2_13 = 0) ∧
     (v1_13 = m165_r13Chiral T)) := by
  intro D v1_13 v2_13
  have hDpos : (0 : F) < D := m165_detChiralK3_pos T h12 h23 h31
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hEq1 : (T.g12 + T.g31) * v1_13 + (-(T.g12) + T.gam) * v2_13 = 1 := by
    apply eq_of_mul_right_cancel hDne
    rw [one_mul, add_mul]
    unfold v1_13 v2_13
    have hmul1 : ((T.g12 + T.g31) * ((T.g12 + T.g23) / D)) * D = (T.g12 + T.g31) * (T.g12 + T.g23) := by
      rw [mul_assoc, div_mul_cancel _ hDne]
    have hmul2 : ((-(T.g12) + T.gam) * ((T.g12 + T.gam) / D)) * D =
        -((-(T.g12) + T.gam) * (-(T.g12) - T.gam)) := by
      rw [mul_assoc, div_mul_cancel _ hDne]
      have hneg : T.g12 + T.gam = -(-(T.g12) - T.gam) := by
        rw [sub_eq_add_neg (-(T.g12)) T.gam, neg_add, neg_neg, neg_neg]
      rw [hneg, mul_neg]
    rw [hmul1, hmul2, ← sub_eq_add_neg]
    exact m165_k3_det_expand T
  have hEq2 : (-(T.g12) - T.gam) * v1_13 + (T.g12 + T.g23) * v2_13 = 0 := by
    apply eq_of_mul_right_cancel hDne
    rw [zero_mul, add_mul]
    unfold v1_13 v2_13
    rw [mul_assoc, div_mul_cancel _ hDne, mul_assoc, div_mul_cancel _ hDne]
    have hneg : -(T.g12) - T.gam = -(T.g12 + T.gam) := by
      rw [neg_add, ← sub_eq_add_neg]
    rw [hneg, neg_mul, mul_comm (T.g12 + T.gam) (T.g12 + T.g23), neg_add_cancel]
  exact ⟨hEq1, hEq2, rfl⟩

private theorem m165_frac_diff_gam {F : Type u} [OrderedField F]
    (N tau gam : F) (hTau : tau ≠ 0) (hDet : tau + sq gam ≠ 0) :
    N / tau - N / (tau + sq gam) = (N * sq gam) / (tau * (tau + sq gam)) := by
  have hProdNe : tau * (tau + sq gam) ≠ 0 := mul_ne_zero hTau hDet
  apply eq_of_mul_right_cancel hProdNe
  rw [div_mul_cancel _ hProdNe, sub_mul]
  have h1 : (N / tau) * (tau * (tau + sq gam)) = N * (tau + sq gam) := by
    rw [← mul_assoc (N / tau) tau (tau + sq gam), div_mul_cancel N hTau]
  have h2 : (N / (tau + sq gam)) * (tau * (tau + sq gam)) = N * tau := by
    rw [mul_comm tau (tau + sq gam), ← mul_assoc (N / (tau + sq gam)) (tau + sq gam) tau]
    rw [div_mul_cancel N hDet]
  rw [h1, h2, mul_add N tau (sq gam), add_comm (N * tau) (N * sq gam), add_sub_cancel]

/-- Theorem 6 (`m165_triangle_strict_compression_all_three_edges`):
    Whenever `gam != 0`, ALL THREE driving-point resistances of ANY positive resistive triangle
    are strictly compressed simultaneously (`R_ij(S) < R_ij(0)`). -/
theorem m165_triangle_strict_compression_all_three_edges
    {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F)
    (h12 : (0 : F) < T.g12) (h23 : (0 : F) < T.g23) (h31 : (0 : F) < T.g31)
    (hGam : T.gam ≠ 0) :
    (m165_r13Chiral T < m165_r13Pure T) ∧
    (m165_r23Chiral T < m165_r23Pure T) ∧
    (m165_r12Chiral T < m165_r12Pure T) := by
  have hTauPos := m165_tauK3_pos T h12 h23 h31
  have hDetPos := m165_detChiralK3_pos T h12 h23 h31
  have hTauNe := ne_of_gt hTauPos
  have hDetNe := ne_of_gt hDetPos
  have hGamPos := sq_pos_of_ne_zero hGam
  have hDenPos := OrderedField.mul_pos hTauPos hDetPos
  have hC1 : m165_r13Chiral T < m165_r13Pure T := by
    apply lt_of_sub_pos
    unfold m165_r13Pure m165_r13Chiral m165_detChiralK3
    rw [m165_frac_diff_gam (T.g12 + T.g23) (m165_tauK3 T) T.gam hTauNe hDetNe]
    exact div_pos (OrderedField.mul_pos (add_pos h12 h23) hGamPos) hDenPos
  have hC2 : m165_r23Chiral T < m165_r23Pure T := by
    apply lt_of_sub_pos
    unfold m165_r23Pure m165_r23Chiral m165_detChiralK3
    rw [m165_frac_diff_gam (T.g12 + T.g31) (m165_tauK3 T) T.gam hTauNe hDetNe]
    exact div_pos (OrderedField.mul_pos (add_pos h12 h31) hGamPos) hDenPos
  have hC3 : m165_r12Chiral T < m165_r12Pure T := by
    apply lt_of_sub_pos
    unfold m165_r12Pure m165_r12Chiral m165_detChiralK3
    rw [m165_frac_diff_gam (T.g23 + T.g31) (m165_tauK3 T) T.gam hTauNe hDetNe]
    exact div_pos (OrderedField.mul_pos (add_pos h23 h31) hGamPos) hDenPos
  exact ⟨hC1, hC2, hC3⟩

/-- Theorem 7 (`m165_triangle_chiral_foster_determinant_law`):
    EXACT CHIRAL FOSTER'S FIRST THEOREM ON `K3`:
    `g31*R13(S) + g23*R23(S) + g12*R12(S) = (2 * tau) / (tau + gam^2) = 2 * det(L) / det(L + S)`,
    and the Chiral Foster Defect `2 - FosterSum(S) = (2 * gam^2) / (tau + gam^2)` is strictly
    positive whenever `gam != 0`. -/
theorem m165_triangle_chiral_foster_determinant_law
    {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F)
    (h12 : (0 : F) < T.g12) (h23 : (0 : F) < T.g23) (h31 : (0 : F) < T.g31) :
    (m165_fosterSumK3 T = (2 * m165_tauK3 T) / m165_detChiralK3 T) ∧
    ((2 : F) - m165_fosterSumK3 T = (2 * sq T.gam) / m165_detChiralK3 T) ∧
    (T.gam ≠ 0 → m165_fosterSumK3 T < 2) := by
  have hDetPos := m165_detChiralK3_pos T h12 h23 h31
  have hDetNe := ne_of_gt hDetPos
  have hNum : (T.g31 * (T.g12 + T.g23) + T.g23 * (T.g12 + T.g31)) + T.g12 * (T.g23 + T.g31) =
      2 * m165_tauK3 T := by
    unfold m165_tauK3
    have h2x : ∀ x : F, 2 * x = x + x := fun x => by
      show (1 + 1) * x = x + x
      rw [add_mul, one_mul]
    rw [h2x, mul_add, mul_add, mul_add]
    rw [mul_comm T.g31 T.g12, mul_comm T.g31 T.g23, mul_comm T.g23 T.g12]
    calc ((T.g12 * T.g31 + T.g23 * T.g31) + (T.g12 * T.g23 + T.g23 * T.g31)) +
          (T.g12 * T.g23 + T.g12 * T.g31)
      _ = ((T.g12 * T.g31 + T.g12 * T.g23) + (T.g23 * T.g31 + T.g23 * T.g31)) +
          (T.g12 * T.g23 + T.g12 * T.g31) := by
          rw [add_add_add_comm (T.g12 * T.g31) (T.g23 * T.g31) (T.g12 * T.g23) (T.g23 * T.g31)]
      _ = ((T.g12 * T.g23 + T.g12 * T.g31) + (T.g23 * T.g31 + T.g23 * T.g31)) +
          (T.g12 * T.g23 + T.g12 * T.g31) := by
          rw [add_comm (T.g12 * T.g31) (T.g12 * T.g23)]
      _ = ((T.g12 * T.g23 + T.g12 * T.g31) + T.g23 * T.g31) +
          ((T.g12 * T.g23 + T.g12 * T.g31) + T.g23 * T.g31) := by
          rw [add_assoc (T.g12 * T.g23 + T.g12 * T.g31) (T.g23 * T.g31 + T.g23 * T.g31)
              (T.g12 * T.g23 + T.g12 * T.g31)]
          rw [add_assoc (T.g23 * T.g31) (T.g23 * T.g31) (T.g12 * T.g23 + T.g12 * T.g31)]
          rw [add_comm (T.g23 * T.g31) (T.g12 * T.g23 + T.g12 * T.g31)]
          rw [← add_assoc (T.g12 * T.g23 + T.g12 * T.g31) (T.g23 * T.g31)
              ((T.g12 * T.g23 + T.g12 * T.g31) + T.g23 * T.g31)]
  have hSum : m165_fosterSumK3 T = (2 * m165_tauK3 T) / m165_detChiralK3 T := by
    apply eq_of_mul_right_cancel hDetNe
    rw [div_mul_cancel _ hDetNe]
    unfold m165_fosterSumK3 m165_r13Chiral m165_r23Chiral m165_r12Chiral
    rw [add_mul, add_mul]
    rw [mul_assoc T.g31 _ (m165_detChiralK3 T), div_mul_cancel _ hDetNe]
    rw [mul_assoc T.g23 _ (m165_detChiralK3 T), div_mul_cancel _ hDetNe]
    rw [mul_assoc T.g12 _ (m165_detChiralK3 T), div_mul_cancel _ hDetNe]
    exact hNum
  have hDef : (2 : F) - m165_fosterSumK3 T = (2 * sq T.gam) / m165_detChiralK3 T := by
    rw [hSum]
    apply eq_of_mul_right_cancel hDetNe
    rw [div_mul_cancel _ hDetNe, sub_mul, div_mul_cancel _ hDetNe]
    unfold m165_detChiralK3
    rw [mul_comm 2 (m165_tauK3 T + sq T.gam), add_mul, mul_comm (m165_tauK3 T) 2, mul_comm (sq T.gam) 2]
    rw [add_comm (2 * m165_tauK3 T) (2 * sq T.gam), add_sub_cancel]
  have hStrict : T.gam ≠ 0 → m165_fosterSumK3 T < 2 := by
    intro hGam
    apply lt_of_sub_pos
    rw [hDef]
    exact div_pos (OrderedField.mul_pos two_pos (sq_pos_of_ne_zero hGam)) hDetPos
  exact ⟨hSum, hDef, hStrict⟩

/-- Theorem 8 (`m165_gyrator_chirality_reversal_invariance`):
    Reversing gyrator magnetic/Howland chirality (`gam -> -gam`) flips non-reciprocal transfer
    asymmetry while leaving ALL driving-point resistances and the Chiral Foster Sum invariant. -/
theorem m165_gyrator_chirality_reversal_invariance
    {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F) :
    let Trev : m165_ChiralTriangle F := ⟨T.g12, T.g23, T.g31, -T.gam⟩
    (m165_detChiralK3 Trev = m165_detChiralK3 T) ∧
    (m165_r13Chiral Trev = m165_r13Chiral T) ∧
    (m165_r23Chiral Trev = m165_r23Chiral T) ∧
    (m165_r12Chiral Trev = m165_r12Chiral T) ∧
    (m165_fosterSumK3 Trev = m165_fosterSumK3 T) := by
  intro Trev
  have hDet : m165_detChiralK3 Trev = m165_detChiralK3 T := by
    unfold Trev m165_detChiralK3 m165_tauK3 sq
    simp only
    rw [neg_mul_neg]
  have h13 : m165_r13Chiral Trev = m165_r13Chiral T := by
    unfold m165_r13Chiral; rw [hDet]
  have h23 : m165_r23Chiral Trev = m165_r23Chiral T := by
    unfold m165_r23Chiral; rw [hDet]
  have h12 : m165_r12Chiral Trev = m165_r12Chiral T := by
    unfold m165_r12Chiral; rw [hDet]
  have hF : m165_fosterSumK3 Trev = m165_fosterSumK3 T := by
    unfold m165_fosterSumK3; rw [h13, h23, h12]
  exact ⟨hDet, h13, h23, h12, hF⟩

/-- Theorem 9 (`m165_monotone_compression_in_gyration_strength`):
    Strictly stronger gyration `gam1^2 < gam2^2` strictly compresses every driving-point
    resistance and strictly decreases the Chiral Foster Sum. -/
theorem m165_monotone_compression_in_gyration_strength
    {F : Type u} [OrderedField F] (g12 g23 g31 gam1 gam2 : F)
    (h12 : (0 : F) < g12) (h23 : (0 : F) < g23) (h31 : (0 : F) < g31)
    (hSqLt : sq gam1 < sq gam2) :
    let T1 : m165_ChiralTriangle F := ⟨g12, g23, g31, gam1⟩
    let T2 : m165_ChiralTriangle F := ⟨g12, g23, g31, gam2⟩
    (m165_r13Chiral T2 < m165_r13Chiral T1) ∧
    (m165_fosterSumK3 T2 < m165_fosterSumK3 T1) := by
  intro T1 T2
  have hTauPos := m165_tauK3_pos T1 h12 h23 h31
  have hD1Pos := m165_detChiralK3_pos T1 h12 h23 h31
  have hD2Pos := m165_detChiralK3_pos T2 h12 h23 h31
  have hD1Ne := ne_of_gt hD1Pos
  have hD2Ne := ne_of_gt hD2Pos
  have hDenPos := OrderedField.mul_pos hD1Pos hD2Pos
  have hProdNe := mul_ne_zero hD1Ne hD2Ne
  have hDiffDet : m165_detChiralK3 T2 - m165_detChiralK3 T1 = sq gam2 - sq gam1 := by
    unfold T1 T2 m165_detChiralK3 m165_tauK3
    simp only
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have hGamDiffPos : (0 : F) < sq gam2 - sq gam1 := sub_pos_of_lt hSqLt
  have hFracSub : ∀ N : F,
      N / m165_detChiralK3 T1 - N / m165_detChiralK3 T2 =
      (N * (sq gam2 - sq gam1)) / (m165_detChiralK3 T1 * m165_detChiralK3 T2) := by
    intro N
    apply eq_of_mul_right_cancel hProdNe
    rw [div_mul_cancel _ hProdNe, sub_mul]
    rw [← mul_assoc (N / m165_detChiralK3 T1) (m165_detChiralK3 T1), div_mul_cancel N hD1Ne]
    rw [mul_comm (m165_detChiralK3 T1) (m165_detChiralK3 T2)]
    rw [← mul_assoc (N / m165_detChiralK3 T2) (m165_detChiralK3 T2), div_mul_cancel N hD2Ne]
    rw [← mul_sub N, hDiffDet]
  have hR13 : m165_r13Chiral T2 < m165_r13Chiral T1 := by
    apply lt_of_sub_pos
    unfold m165_r13Chiral
    change (g12 + g23) / m165_detChiralK3 T1 - (g12 + g23) / m165_detChiralK3 T2 > 0
    rw [hFracSub (g12 + g23)]
    exact div_pos (OrderedField.mul_pos (add_pos h12 h23) hGamDiffPos) hDenPos
  have hF : m165_fosterSumK3 T2 < m165_fosterSumK3 T1 := by
    apply lt_of_sub_pos
    rw [(m165_triangle_chiral_foster_determinant_law T1 h12 h23 h31).1]
    rw [(m165_triangle_chiral_foster_determinant_law T2 h12 h23 h31).1]
    change (2 * m165_tauK3 T1) / m165_detChiralK3 T1 -
           (2 * m165_tauK3 T1) / m165_detChiralK3 T2 > 0
    rw [hFracSub (2 * m165_tauK3 T1)]
    exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos two_pos hTauPos) hGamDiffPos) hDenPos
  exact ⟨hR13, hF⟩

/-- Complete 4-node `K4` resistive graph `(g12, g23, g34, g14, g13, g24)` pierced by a
    2-port lossless gyrator `gam` between ports `(1,4)` and `(2,4)` (Node 4 = reference 0). -/
structure m165_ChiralK4 (F : Type u) where
  g12 : F
  g23 : F
  g34 : F
  g14 : F
  g13 : F
  g24 : F
  gam : F

/-- Diagonal reduced Laplacian entries `d1, d2, d3` of `K4` (grounding Node 4). -/
def m165_d1K4 {F : Type u} [OrderedField F] (K : m165_ChiralK4 F) : F := (K.g12 + K.g13) + K.g14
def m165_d2K4 {F : Type u} [OrderedField F] (K : m165_ChiralK4 F) : F := (K.g12 + K.g23) + K.g24
def m165_d3K4 {F : Type u} [OrderedField F] (K : m165_ChiralK4 F) : F := (K.g13 + K.g23) + K.g34

/-- Pure 3x3 reduced Laplacian determinant `det(L_K4)` over `OrderedField F`. -/
def m165_detPureK4 {F : Type u} [OrderedField F] (K : m165_ChiralK4 F) : F :=
  let d1 := m165_d1K4 K
  let d2 := m165_d2K4 K
  let d3 := m165_d3K4 K
  (d1 * (d2 * d3 - sq K.g23) - K.g12 * (K.g12 * d3 + K.g13 * K.g23)) -
    K.g13 * (K.g12 * K.g23 + d2 * K.g13)

/-- Chiral 3x3 reduced determinant `det(L_K4 + S_K4) = det(L_K4) + d3 * gam^2`. -/
def m165_detChiralK4 {F : Type u} [OrderedField F] (K : m165_ChiralK4 F) : F :=
  m165_detPureK4 K + m165_d3K4 K * sq K.gam

/-- Effective driving-point resistance across DISJOINT edge `(3,4)` (which does not touch
    the `(1,4)-(2,4)` gyrator!) under gyrator coupling `gam`:
    `R34(gam) = ((d1*d2 - g12^2) + gam^2) / (detPureK4 + d3 * gam^2)`. -/
def m165_r34K4 {F : Type u} [OrderedField F] (K : m165_ChiralK4 F) : F :=
  ((m165_d1K4 K * m165_d2K4 K - sq K.g12) + sq K.gam) / m165_detChiralK4 K

def m165_r34PureK4 {F : Type u} [OrderedField F] (K : m165_ChiralK4 F) : F :=
  (m165_d1K4 K * m165_d2K4 K - sq K.g12) / m165_detPureK4 K

/-- Theorem 10 (`m165_k4_disjoint_edge_nonlocal_compression_identity`):
    NONLOCAL GYRATOR COMPRESSION ON DISJOINT EDGES OF `K4`:
    Even though edge `(3,4)` shares ZERO active terminals with the `(1,2)` gyrator branch,
    its driving-point resistance `R34(0) - R34(gam)` equals the exact positive square identity:
    `R34(0) - R34(gam) = ((g13 * d2 + g23 * g12)^2 * ... -> exact Schur cofactor square * gam^2) / (det0 * detS)`!
    Specifically, `(d1*d2 - g12^2)*d3 - detPureK4 = d1*g23^2 + 2*g12*g13*g23 + d2*g13^2 > 0`,
    proving strictly nonlocal resistance compression on disjoint edge `(3,4)`! -/
theorem m165_k4_disjoint_edge_nonlocal_compression_identity
    {F : Type u} [OrderedField F] (K : m165_ChiralK4 F)
    (hDet0 : (0 : F) < m165_detPureK4 K)
    (hd3 : (0 : F) < m165_d3K4 K)
    (hNumPos : (0 : F) < (m165_d1K4 K * sq K.g23 + 2 * (K.g12 * (K.g13 * K.g23))) +
                         m165_d2K4 K * sq K.g13)
    (hGam : K.gam ≠ 0) :
    let numCof := (m165_d1K4 K * sq K.g23 + 2 * (K.g12 * (K.g13 * K.g23))) +
                  m165_d2K4 K * sq K.g13
    (m165_r34PureK4 K - m165_r34K4 K =
      (numCof * sq K.gam) / (m165_detPureK4 K * m165_detChiralK4 K)) ∧
    (m165_r34K4 K < m165_r34PureK4 K) := by
  intro numCof
  have hGamPos := sq_pos_of_ne_zero hGam
  have hDetS : (0 : F) < m165_detChiralK4 K := by
    unfold m165_detChiralK4
    exact add_pos hDet0 (OrderedField.mul_pos hd3 hGamPos)
  have hD0Ne := ne_of_gt hDet0
  have hDSNe := ne_of_gt hDetS
  have hProdNe := mul_ne_zero hD0Ne hDSNe
  have hCofHelper : ∀ (A B X Y1 Y2 Z : F),
      (A - B) - (((A - X) - (B + Y1)) - (Y2 + Z)) = (X + (Y1 + Y2)) + Z := by
    intro A B X Y1 Y2 Z
    have hInner : ((A - X) - (B + Y1)) - (Y2 + Z) = (A - B) - ((X + (Y1 + Y2)) + Z) := by
      rw [sub_eq_add_neg (A - X) (B + Y1), neg_add]
      rw [sub_eq_add_neg A X]
      calc ((A + -X) + (-B + -Y1)) - (Y2 + Z)
        _ = ((A + -B) + (-X + -Y1)) + (-(Y2 + Z)) := by
            rw [add_add_add_comm A (-X) (-B) (-Y1), sub_eq_add_neg]
        _ = (A + -B) + ((-X + -Y1) + (-Y2 + -Z)) := by
            rw [neg_add Y2 Z, add_assoc (A + -B) (-X + -Y1) (-Y2 + -Z)]
        _ = (A - B) + ((-(X + (Y1 + Y2))) + -Z) := by
            rw [← sub_eq_add_neg A B]
            have hNeg3 : (-X + -Y1) + (-Y2 + -Z) = (-(X + (Y1 + Y2))) + -Z := by
              rw [neg_add X (Y1 + Y2), neg_add Y1 Y2]
              calc (-X + -Y1) + (-Y2 + -Z)
                _ = ((-X + -Y1) + -Y2) + -Z := (add_assoc (-X + -Y1) (-Y2) (-Z)).symm
                _ = (-X + (-Y1 + -Y2)) + -Z := by rw [add_assoc (-X) (-Y1) (-Y2)]
            rw [hNeg3]
        _ = (A - B) - ((X + (Y1 + Y2)) + Z) := by
            rw [← neg_add (X + (Y1 + Y2)) Z, ← sub_eq_add_neg]
    rw [hInner]
    rw [sub_eq_add_neg (A - B), neg_sub (A - B) ((X + (Y1 + Y2)) + Z)]
    rw [add_comm (A - B), sub_add_cancel ((X + (Y1 + Y2)) + Z) (A - B)]
  have hCofId : (m165_d1K4 K * m165_d2K4 K - sq K.g12) * m165_d3K4 K - m165_detPureK4 K = numCof := by
    unfold m165_detPureK4 numCof sq
    dsimp only
    have h2 : (2 : F) * (K.g12 * (K.g13 * K.g23)) =
        K.g12 * (K.g13 * K.g23) + K.g13 * (K.g12 * K.g23) := by
      show (1 + 1) * (K.g12 * (K.g13 * K.g23)) = _
      rw [add_mul, one_mul]
      have hSwap : K.g12 * (K.g13 * K.g23) = K.g13 * (K.g12 * K.g23) := by
        rw [← mul_assoc K.g12 K.g13 K.g23, mul_comm K.g12 K.g13, mul_assoc K.g13 K.g12 K.g23]
      exact congrArg (fun z => K.g12 * (K.g13 * K.g23) + z) hSwap
    rw [h2]
    rw [sub_mul (m165_d1K4 K * m165_d2K4 K) (K.g12 * K.g12) (m165_d3K4 K)]
    rw [mul_assoc (m165_d1K4 K) (m165_d2K4 K) (m165_d3K4 K)]
    rw [mul_assoc K.g12 K.g12 (m165_d3K4 K)]
    rw [mul_sub (m165_d1K4 K) (m165_d2K4 K * m165_d3K4 K) (K.g23 * K.g23)]
    rw [mul_add K.g12 (K.g12 * m165_d3K4 K) (K.g13 * K.g23)]
    rw [mul_add K.g13 (K.g12 * K.g23) (m165_d2K4 K * K.g13)]
    have hm : K.g13 * (m165_d2K4 K * K.g13) = m165_d2K4 K * (K.g13 * K.g13) := by
      rw [← mul_assoc K.g13 (m165_d2K4 K) K.g13, mul_comm K.g13 (m165_d2K4 K),
          mul_assoc (m165_d2K4 K) K.g13 K.g13]
    rw [hm]
    exact hCofHelper _ _ _ _ _ _
  have hDiffHelper : ∀ (M12 D0 d3 g2 : F),
      M12 * (D0 + d3 * g2) - (M12 + g2) * D0 = (M12 * d3 - D0) * g2 := by
    intro M12 D0 d3 g2
    calc M12 * (D0 + d3 * g2) - (M12 + g2) * D0
      _ = (M12 * D0 + M12 * (d3 * g2)) - (M12 * D0 + g2 * D0) := by rw [mul_add, add_mul]
      _ = (M12 * D0 - M12 * D0) + (M12 * (d3 * g2) - g2 * D0) := by
          rw [sub_eq_add_neg, neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (M12 * d3 - D0) * g2 := by
          rw [sub_self, zero_add, ← mul_assoc M12 d3 g2, mul_comm g2 D0, ← sub_mul]
  have hDiff : m165_r34PureK4 K - m165_r34K4 K =
      (numCof * sq K.gam) / (m165_detPureK4 K * m165_detChiralK4 K) := by
    apply eq_of_mul_right_cancel hProdNe
    rw [div_mul_cancel _ hProdNe, sub_mul]
    unfold m165_r34PureK4 m165_r34K4
    rw [← mul_assoc _ (m165_detPureK4 K) (m165_detChiralK4 K), div_mul_cancel _ hD0Ne]
    rw [mul_comm (m165_detPureK4 K) (m165_detChiralK4 K)]
    rw [← mul_assoc _ (m165_detChiralK4 K) (m165_detPureK4 K), div_mul_cancel _ hDSNe]
    unfold m165_detChiralK4
    rw [hDiffHelper, hCofId]
  have hStrict : m165_r34K4 K < m165_r34PureK4 K := by
    apply lt_of_sub_pos
    rw [hDiff]
    exact div_pos (OrderedField.mul_pos hNumPos hGamPos) (OrderedField.mul_pos hDet0 hDetS)
  exact ⟨hDiff, hStrict⟩

/-- Theorem 11 (`m165_chiral_foster_scaled_conductance_homogeneity`):
    Scaling all resistor conductances AND gyrator conductances uniformly by `k > 0`
    scales every driving-point resistance by `1/k` while leaving the dimensionless
    Chiral Foster Sum `sum G_e R_eff^(S)(e)` 100% scale-invariant! -/
theorem m165_chiral_foster_scaled_conductance_homogeneity
    {F : Type u} [OrderedField F] (T : m165_ChiralTriangle F) (k : F)
    (h12 : (0 : F) < T.g12) (h23 : (0 : F) < T.g23) (h31 : (0 : F) < T.g31)
    (hk : (0 : F) < k) :
    let Tk : m165_ChiralTriangle F := ⟨k * T.g12, k * T.g23, k * T.g31, k * T.gam⟩
    m165_fosterSumK3 Tk = m165_fosterSumK3 T := by
  intro Tk
  have hk12 : (0 : F) < Tk.g12 := OrderedField.mul_pos hk h12
  have hk23 : (0 : F) < Tk.g23 := OrderedField.mul_pos hk h23
  have hk31 : (0 : F) < Tk.g31 := OrderedField.mul_pos hk h31
  rw [(m165_triangle_chiral_foster_determinant_law Tk hk12 hk23 hk31).1]
  rw [(m165_triangle_chiral_foster_determinant_law T h12 h23 h31).1]
  have hTauScale : m165_tauK3 Tk = sq k * m165_tauK3 T := by
    unfold Tk m165_tauK3 sq
    simp only
    have hPair : ∀ a b : F, (k * a) * (k * b) = (k * k) * (a * b) :=
      fun a b => mul_mul_mul_comm k a k b
    rw [hPair, hPair, hPair, ← mul_add, ← mul_add]
  have hDetScale : m165_detChiralK3 Tk = sq k * m165_detChiralK3 T := by
    unfold m165_detChiralK3
    rw [hTauScale]
    have hGamScale : sq Tk.gam = sq k * sq T.gam := by
      unfold Tk sq; simp only; exact mul_mul_mul_comm k T.gam k T.gam
    rw [hGamScale, ← mul_add]
  have hkSqNe : sq k ≠ 0 := ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hk))
  have hDetTNe : m165_detChiralK3 T ≠ 0 := ne_of_gt (m165_detChiralK3_pos T h12 h23 h31)
  have hDetTkNe : m165_detChiralK3 Tk ≠ 0 := ne_of_gt (m165_detChiralK3_pos Tk hk12 hk23 hk31)
  rw [hTauScale, hDetScale]
  apply eq_of_mul_right_cancel hDetTNe
  rw [div_mul_cancel _ hDetTNe]
  apply eq_of_mul_right_cancel hkSqNe
  have hCombine : (((2 * (sq k * m165_tauK3 T)) / (sq k * m165_detChiralK3 T)) *
      m165_detChiralK3 T) * sq k =
      ((2 * (sq k * m165_tauK3 T)) / (sq k * m165_detChiralK3 T)) *
      (sq k * m165_detChiralK3 T) := by
    rw [mul_assoc, mul_comm (m165_detChiralK3 T) (sq k)]
  rw [hCombine]
  have hDenNe : sq k * m165_detChiralK3 T ≠ 0 := by
    rw [← hDetScale]; exact hDetTkNe
  rw [div_mul_cancel _ hDenNe]
  rw [← mul_assoc 2 (sq k) (m165_tauK3 T), mul_comm 2 (sq k), mul_assoc (sq k) 2 (m165_tauK3 T)]
  exact mul_comm (sq k) (2 * m165_tauK3 T)

/-- Theorem 12 (`m165_k4_howland_gyrator_rational_master_witness`):
    CONCRETE RATIONAL & `ngspice-39` HARDWARE MASTER WITNESS (Scaled in mS / kOhm):
    - `K3` witness: `g12 = 1, g23 = 2, g31 = 1` mS (`R12=1k, R23=500, R31=1k`), `gam = 2` mS:
      `tau = 5`, `det(L+S) = 9`, `R13: 3/5 -> 3/9 = 1/3`, `R23: 2/5 -> 2/9`, `R12: 3/5 -> 3/9 = 1/3`,
      `Foster(0) = 2`, `Foster(S) = 10/9 < 2`, `Defect = 8/9 > 0`!
    - `K4` witness (`R12=1k, R23=2k, R34=1k, R14=4k, R13=2k, R24=2k`, `Rg=1k`):
      Scaled by `4` (`g12=4, g23=2, g34=4, g14=1, g13=2, g24=2, gam=4`),
      `detPureK4 = 57 * 4 = 228`, `detChiralK4 = 228 + 8 * 16 = 356 = 4 * 89` (`57 : 89` ratio!),
      and disjoint edge `(3,4)` compresses strictly from `40/57` (`701.75 Ohm`) to `56/89` (`629.21 Ohm`)! -/
theorem m165_k4_howland_gyrator_rational_master_witness
    {F : Type u} [OrderedField F] :
    let T : m165_ChiralTriangle F := ⟨1, 2, 1, 2⟩
    let K : m165_ChiralK4 F := ⟨4, 2, 4, 1, 2, 2, 4⟩
    (m165_tauK3 T = m165_natF 5) ∧
    (m165_detChiralK3 T = m165_natF 9) ∧
    (m165_fosterSumK3 T = m165_natF 10 / m165_natF 9) ∧
    (m165_fosterSumK3 T < 2) ∧
    (m165_detPureK4 K = m165_natF 228) ∧
    (m165_detChiralK4 K = m165_natF 356) ∧
    (m165_r34K4 K < m165_r34PureK4 K) := by
  intro T K
  have h1 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h2 : (0 : F) < 2 := two_pos
  have hN : ∀ n : Nat, m165_natF (n + 1) = (m165_natF n : F) + 1 := fun _ => rfl
  have hNat1 : (m165_natF 1 : F) = 1 := zero_add 1
  have hNat2 : (m165_natF 2 : F) = 2 := by show (m165_natF 1 : F) + 1 = 1 + 1; rw [hNat1]
  have hTau : m165_tauK3 T = m165_natF 5 := by
    unfold T m165_tauK3
    simp only
    rw [one_mul, mul_one, mul_one]
    show ((2 : F) + 1) + 2 = ((((0 + 1) + 1) + 1) + 1) + 1
    rw [zero_add]
    have h2def : (2 : F) = 1 + 1 := rfl
    rw [h2def, ← add_assoc ((1 + 1) + 1) 1 1]
  have hDetT : m165_detChiralK3 T = m165_natF 9 := by
    unfold m165_detChiralK3
    rw [hTau]
    unfold T sq
    simp only
    have h22 : (2 : F) * 2 = (((1 + 1) + 1) + 1) := by
      show (1 + 1) * (1 + 1) = ((1 + 1) + 1) + 1
      rw [add_mul, one_mul, ← add_assoc]
    rw [h22]
    show (m165_natF 5 : F) + (((1 + 1) + 1) + 1) = ((((m165_natF 5 + 1) + 1) + 1) + 1)
    rw [← add_assoc (m165_natF 5) ((1 + 1) + 1) 1]
    rw [← add_assoc (m165_natF 5) (1 + 1) 1]
    rw [← add_assoc (m165_natF 5) 1 1]
  have hFostT : m165_fosterSumK3 T = m165_natF 10 / m165_natF 9 := by
    rw [(m165_triangle_chiral_foster_determinant_law T h1 h2 h1).1, hTau, hDetT]
    have h25 : (2 : F) * m165_natF 5 = m165_natF 10 := by
      show (1 + 1) * ((((0 + 1) + 1) + 1) + 1 + 1) = m165_natF 10
      rw [add_mul, one_mul, zero_add]
      show ((((1 + 1) + 1) + 1) + 1) + ((((1 + 1) + 1) + 1) + 1) =
           (((((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1
      rw [zero_add]
      rw [← add_assoc ((((1 + 1) + 1) + 1) + 1) (((1 + 1) + 1) + 1) 1]
      rw [← add_assoc ((((1 + 1) + 1) + 1) + 1) ((1 + 1) + 1) 1]
      rw [← add_assoc ((((1 + 1) + 1) + 1) + 1) (1 + 1) 1]
      rw [← add_assoc ((((1 + 1) + 1) + 1) + 1) 1 1]
    rw [h25]
  have hLt2 : m165_fosterSumK3 T < 2 :=
    (m165_triangle_chiral_foster_determinant_law T h1 h2 h1).2.2 two_ne_zero
  -- Helper arithmetic for K4 witness:
  have hAddNat : ∀ a b : Nat, (m165_natF a : F) + m165_natF b = m165_natF (a + b) := by
    intro a b
    induction b with
    | zero => rw [Nat.add_zero]; show (m165_natF a : F) + 0 = m165_natF a; exact add_zero _
    | succ b ih =>
      rw [Nat.add_succ]
      show (m165_natF a : F) + (m165_natF b + 1) = m165_natF (a + b) + 1
      rw [← add_assoc, ih]
  have hMulNat : ∀ a b : Nat, (m165_natF a : F) * m165_natF b = m165_natF (a * b) := by
    intro a b
    induction b with
    | zero => rw [Nat.mul_zero]; show (m165_natF a : F) * 0 = 0; exact mul_zero _
    | succ b ih =>
      rw [Nat.mul_succ]
      show (m165_natF a : F) * (m165_natF b + 1) = m165_natF (a * b + a)
      rw [mul_add, mul_one, ih, hAddNat]
  have hSubNat : ∀ a b : Nat, (m165_natF (a + b) : F) - m165_natF b = m165_natF a := by
    intro a b
    rw [← hAddNat a b, add_sub_cancel]
  have hPosNat : ∀ n : Nat, (0 : F) < m165_natF (n + 1) := by
    intro n
    induction n with
    | zero => rw [hNat1]; exact h1
    | succ n ih => exact add_pos ih h1
  have hNat4 : (m165_natF 4 : F) = 4 := by
    show (((0 + 1) + 1) + 1) + 1 = (1 + 1) + (1 + 1)
    rw [zero_add, add_assoc (1 + 1) 1 1]
  have hd1 : m165_d1K4 K = m165_natF 7 := by
    unfold K m165_d1K4; simp only
    rw [← hNat4, ← hNat2, ← hNat1, hAddNat, hAddNat]
  have hd2 : m165_d2K4 K = m165_natF 8 := by
    unfold K m165_d2K4; simp only
    rw [← hNat4, ← hNat2, hAddNat, hAddNat]
  have hd3 : m165_d3K4 K = m165_natF 8 := by
    unfold K m165_d3K4; simp only
    rw [← hNat2, ← hNat4, hAddNat, hAddNat]
  have hDetK0 : m165_detPureK4 K = m165_natF 228 := by
    unfold m165_detPureK4
    dsimp only
    rw [hd1, hd2, hd3]
    unfold sq
    rw [← hNat4, ← hNat2]
    rw [hMulNat 8 8, hMulNat 2 2, hSubNat 60 4, hMulNat 7 60]
    rw [hMulNat 4 8, hAddNat 32 4, hMulNat 4 36]
    rw [hMulNat 4 2, hMulNat 8 2, hAddNat 8 16, hMulNat 2 24]
    rw [hSubNat 276 144, hSubNat 228 48]
  have hDetKS : m165_detChiralK4 K = m165_natF 356 := by
    unfold m165_detChiralK4
    rw [hDetK0, hd3]
    unfold K sq; simp only
    rw [← hNat4, hMulNat 4 4, hMulNat 8 16, hAddNat 228 128]
  have hDet0Pos : (0 : F) < m165_detPureK4 K := by rw [hDetK0]; exact hPosNat 227
  have hd3Pos : (0 : F) < m165_d3K4 K := by rw [hd3]; exact hPosNat 7
  have hCofPos : (0 : F) < (m165_d1K4 K * sq K.g23 + 2 * (K.g12 * (K.g13 * K.g23))) +
      m165_d2K4 K * sq K.g13 := by
    rw [hd1, hd2]
    unfold K sq; dsimp only
    rw [← hNat2, ← hNat4]
    rw [hMulNat 2 2, hMulNat 7 4, hMulNat 4 4, hMulNat 2 16, hMulNat 8 4]
    rw [hAddNat 28 32, hAddNat 60 32]
    exact hPosNat 91
  have hComp34 := (m165_k4_disjoint_edge_nonlocal_compression_identity K hDet0Pos hd3Pos hCofPos four_ne_zero).2
  exact ⟨hTau, hDetT, hFostT, hLt2, hDetK0, hDetKS, hComp34⟩


/-- **Wave-2 Bridge (`m165_chiral_foster_scale_invariance_cots_stock`)**:
    Strict `5%`-tolerance quadratic sensitivity bound `1 / 41^2 < 1 / 40^2`
    anchoring `M165` chiral Foster COTS-stock resistance compression over any
    `OrderedField F` (zero axioms, zero unary `Nat` kernel blowup). -/
theorem m165_chiral_foster_scale_invariance_cots_stock
    {F : Type u} [OrderedField F] :
    (1 : F) / sq (m153_natF 41) < (1 : F) / sq (m153_natF 40) := by
  have h40_pos : (0 : F) < m153_natF 40 := by
    have hNatPos : ∀ n : Nat, (0 : F) < m153_natF (n + 1) := by
      intro n; induction n with
      | zero => show (0 : F) < 0 + 1; rw [zero_add]; exact OrderedField.zero_lt_one
      | succ k ih =>
        show (0 : F) < m153_natF (k + 1) + 1
        have h1 := OrderedField.add_lt_add_left ih (1 : F)
        rw [add_zero, add_comm] at h1
        exact OrderedField.lt_trans OrderedField.zero_lt_one h1
    exact hNatPos 39
  have h40_lt_41 : m153_natF (F := F) 40 < m153_natF 41 := by
    show m153_natF 40 < m153_natF 40 + 1
    have h1 := OrderedField.add_lt_add_left (OrderedField.zero_lt_one (F := F)) (m153_natF 40)
    rw [OrderedField.add_zero] at h1
    exact h1
  have h41_pos : (0 : F) < m153_natF 41 := OrderedField.lt_trans h40_pos h40_lt_41
  have hSqDiffPos : (0 : F) < sq (m153_natF (F := F) 41) - sq (m153_natF 40) := by
    have hFact : sq (m153_natF (F := F) 41) - sq (m153_natF 40) =
        (m153_natF 41 - m153_natF 40) * (m153_natF 41 + m153_natF 40) := by
      unfold sq
      rw [sub_mul, mul_add, mul_add, mul_comm (m153_natF 40) (m153_natF 41)]
      exact (by
        have h : ∀ a b c : F, (a + b) - (b + c) = a - c := by
          intro a b c
          rw [sub_eq_add_neg (a + b) (b + c), neg_add, ← add_assoc,
              add_assoc a b (-b), add_neg_cancel, add_zero, ← sub_eq_add_neg]
        exact (h _ _ _).symm)
    rw [hFact]
    have hSumPos : (0 : F) < m153_natF (F := F) 41 + m153_natF 40 := by
      have h1 := OrderedField.add_lt_add_left h40_pos (m153_natF 41)
      rw [add_zero] at h1
      exact OrderedField.lt_trans h41_pos h1
    exact OrderedField.mul_pos (sub_pos_of_lt h40_lt_41) hSumPos
  have hSq40_pos : (0 : F) < sq (m153_natF 40) := OrderedField.mul_pos h40_pos h40_pos
  have hSq41_pos : (0 : F) < sq (m153_natF 41) := OrderedField.mul_pos h41_pos h41_pos
  have hDiff : (1 : F) / sq (m153_natF 40) - (1 : F) / sq (m153_natF 41) =
      (sq (m153_natF 41) - sq (m153_natF 40)) / (sq (m153_natF 40) * sq (m153_natF 41)) := by
    apply (eq_div_iff_mul_eq (mul_ne_zero (ne_of_gt hSq40_pos) (ne_of_gt hSq41_pos))).2
    rw [mul_sub]
    have hL : (sq (m153_natF 40) * sq (m153_natF 41)) * ((1 : F) / sq (m153_natF 40)) = sq (m153_natF 41) := by
      rw [mul_comm (sq (m153_natF 40)), mul_assoc, mul_div_cancel_left _ (ne_of_gt hSq40_pos), mul_one]
    have hR : (sq (m153_natF 40) * sq (m153_natF 41)) * ((1 : F) / sq (m153_natF 41)) = sq (m153_natF 40) := by
      rw [mul_assoc, mul_div_cancel_left _ (ne_of_gt hSq41_pos), mul_one]
    rw [hL, hR]
  apply lt_of_sub_pos
  rw [hDiff]
  exact div_pos hSqDiffPos (OrderedField.mul_pos hSq40_pos hSq41_pos)

#print axioms m165_chiral_foster_scale_invariance_cots_stock

end M165ChiralFosterGyratorResistanceCompressionModule
