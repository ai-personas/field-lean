/-! ## Module 4: Operational Graph Building Blocks & Emergent KCL / Faraday-Tellegen -/

structure CircuitGraph (V E : Nat) where
  src : Fin E → Fin V
  dst : Fin E → Fin V

def divergence {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → F) (v : Fin V) : F :=
  finSum E (fun e => (if G.src e = v then i e else 0) - (if G.dst e = v then i e else 0))

def coboundary {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (e : Fin E) : F :=
  phi (G.src e) - phi (G.dst e)

section EmergentGraphLaws

variable {F : Type u} [OrderedField F]

theorem dot_sub_left {n : Nat} (x y z : Fin n → F) :
    dot (fun k => x k - y k) z = dot x z - dot y z := by
  unfold dot
  calc finSum n (fun k => (x k - y k) * z k)
    _ = finSum n (fun k => x k * z k - y k * z k) := finSum_congr (fun k => sub_mul _ _ _)
    _ = finSum n (fun k => x k * z k) - finSum n (fun k => y k * z k) := finSum_sub n _ _

theorem dot_zero_right {n : Nat} (x y : Fin n → F) (hy : ∀ k, y k = 0) :
    dot x y = 0 := by
  unfold dot
  calc finSum n (fun k => x k * y k)
    _ = finSum n (fun _ => (0 : F)) := finSum_congr (fun k => by rw [hy k, mul_zero])
    _ = 0 := finSum_zero n

theorem finSum_divergence_zero {V E : Nat} (G : CircuitGraph V E) (i : Fin E → F) :
    finSum V (divergence G i) = 0 := by
  unfold divergence
  calc finSum V (fun v => finSum E (fun e =>
          (if G.src e = v then i e else 0) - (if G.dst e = v then i e else 0)))
    _ = finSum E (fun e => finSum V (fun v =>
          (if G.src e = v then i e else 0) - (if G.dst e = v then i e else 0))) :=
        finSum_comm V E _
    _ = finSum E (fun _ => (0 : F)) := by
        apply finSum_congr
        intro e
        rw [finSum_sub, finSum_ite_eq V (G.src e), finSum_ite_eq V (G.dst e), sub_self]
    _ = 0 := finSum_zero E

/-- **Emergent Global Charge Conservation**: From local region inflow accounting alone
    (`dq_node v = - divergence G i v`), total region charge rate vanishes identically. -/
theorem emergent_global_charge_conservation {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → F) (dq_node : Fin V → F)
    (h_local_continuity : ∀ v : Fin V, dq_node v = -(divergence G i v)) :
    finSum V dq_node = 0 := by
  calc finSum V dq_node
    _ = finSum V (fun v => -(divergence G i v)) := finSum_congr h_local_continuity
    _ = -(finSum V (divergence G i)) := finSum_neg V _
    _ = 0 := by rw [finSum_divergence_zero, neg_zero]

/-- **Emergent KCL**: Local charge accounting + Gauss neutrality (`dq_node v = 0`)
    forces `divergence G i v = 0` at every interior conductor node. -/
theorem emergent_kcl {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → F) (dq_node : Fin V → F)
    (h_local_continuity : ∀ v : Fin V, dq_node v = -(divergence G i v))
    (h_gauss_neutrality : ∀ v : Fin V, dq_node v = 0) :
    ∀ v : Fin V, divergence G i v = 0 :=
  fun v => eq_zero_of_neg_eq_zero ((h_local_continuity v).symm.trans (h_gauss_neutrality v))

/-- **Discrete Green-Gauss Adjoint Identity** (`⟨d⁰ phi, i⟩_E = ⟨phi, ∂₁ i⟩_V`):
    Proved purely by double-sum Fubini commutation (`finSum_comm`), zero energy principles. -/
theorem discrete_green_gauss {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (i : Fin E → F) :
    dot (coboundary G phi) i = dot phi (divergence G i) := by
  apply Eq.symm
  calc dot phi (divergence G i)
    _ = finSum V (fun v => finSum E (fun e =>
          (if G.src e = v then phi v * i e else 0) -
          (if G.dst e = v then phi v * i e else 0))) := by
        apply finSum_congr
        intro v
        calc phi v * divergence G i v
          _ = finSum E (fun e =>
                phi v * ((if G.src e = v then i e else 0) -
                         (if G.dst e = v then i e else 0))) := mul_finSum E (phi v) _
          _ = finSum E (fun e =>
                (if G.src e = v then phi v * i e else 0) -
                (if G.dst e = v then phi v * i e else 0)) :=
              finSum_congr (fun e => by rw [mul_sub, mul_ite_zero, mul_ite_zero])
    _ = finSum E (fun e => finSum V (fun v =>
          (if G.src e = v then phi v * i e else 0) -
          (if G.dst e = v then phi v * i e else 0))) := finSum_comm V E _
    _ = dot (coboundary G phi) i := by
        apply finSum_congr
        intro e
        rw [finSum_sub, finSum_ite_eq V (G.src e), finSum_ite_eq V (G.dst e), ← sub_mul]
        rfl

/-- **Emergent Faraday-Tellegen Identity**:
    Under `divergence G i = 0` and Faraday decomposition `v e = coboundary G phi e - dPhi e`,
    `dot v i + dot dPhi i = 0` emerges algebraically. -/
theorem emergent_faraday_tellegen {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (v dPhi i : Fin E → F)
    (h_div : ∀ w : Fin V, divergence G i w = 0)
    (h_faraday : ∀ e : Fin E, v e = coboundary G phi e - dPhi e) :
    dot v i + dot dPhi i = 0 := by
  have hv : dot v i = dot (fun e => coboundary G phi e - dPhi e) i :=
    finSum_congr (fun e => by rw [h_faraday e])
  calc dot v i + dot dPhi i
    _ = (dot (coboundary G phi) i - dot dPhi i) + dot dPhi i := by rw [hv, dot_sub_left]
    _ = dot (coboundary G phi) i := sub_add_cancel _ _
    _ = dot phi (divergence G i) := discrete_green_gauss G phi i
    _ = 0 := dot_zero_right phi (divergence G i) h_div

/-- **Emergent Faraday Cycle Law (Refutation of Naive KVL)**:
    Around any closed cycle `c` (`divergence G c = 0`), `dot v c = -(dot dPhi c)`.
    Hence naive KVL (`dot v c = 0`) is FALSE whenever `dot dPhi c ≠ 0`! -/
theorem emergent_faraday_loop_law {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (v dPhi c : Fin E → F)
    (h_cycle : ∀ w : Fin V, divergence G c w = 0)
    (h_faraday : ∀ e : Fin E, v e = coboundary G phi e - dPhi e) :
    dot v c = -(dot dPhi c) := by
  have h := emergent_faraday_tellegen G phi v dPhi c h_cycle h_faraday
  rw [add_comm] at h
  exact eq_neg_of_add_eq_zero h

end EmergentGraphLaws
