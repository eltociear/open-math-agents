import OMAStatements.S_mo_63484
import Mathlib

namespace OMA.P_mo_63484

open OMA.S_mo_63484

variable (V : SymplecticModule)

theorem om_zero_right (z : V.Carrier) : V.omega z V.zero = 0 := by
  have h := V.omega_add_right z V.zero V.zero
  rw [V.zero_add] at h
  linarith

theorem om_zero_left (z : V.Carrier) : V.omega V.zero z = 0 := by
  have h := V.omega_add_left V.zero V.zero z
  rw [V.zero_add] at h
  linarith

theorem idem_zero (a : V.Carrier) (h : V.add a a = a) : a = V.zero := by
  have h2 : V.add (V.add a a) (V.neg a) = V.add a (V.neg a) := by rw [h]
  rw [V.add_assoc, V.add_neg, V.add_comm, V.zero_add] at h2
  exact h2

theorem inv_uniq (a b : V.Carrier) (h : V.add a b = V.zero) : b = V.neg a := by
  have : V.add (V.neg a) (V.add a b) = V.neg a := by rw [h, V.add_comm, V.zero_add]
  rw [← V.add_assoc, V.add_comm (V.neg a) a, V.add_neg, V.zero_add] at this
  exact this

variable {V}

theorem P_zero (P : SymplecticAuto V) : P.toFun V.zero = V.zero := by
  apply idem_zero
  rw [← P.map_add, V.zero_add]

theorem P_neg (P : SymplecticAuto V) (x : V.Carrier) : P.toFun (V.neg x) = V.neg (P.toFun x) := by
  apply inv_uniq
  rw [← P.map_add, V.add_neg, P_zero]

theorem kerR {A B : SymplecticAuto V} {u : V.Carrier × V.Carrier} (h : InMeyerKernel A B u)
    (z : V.Carrier) :
    V.omega z (A.invFun u.1) - V.omega z u.1 + V.omega z (B.toFun u.2) - V.omega z u.2 = 0 := by
  have := congrArg (V.omega z) h
  simp only [smSub, V.omega_add_right, V.omega_neg_right, om_zero_right] at this
  linarith

theorem kerL {A B : SymplecticAuto V} {u : V.Carrier × V.Carrier} (h : InMeyerKernel A B u)
    (z : V.Carrier) :
    V.omega (A.invFun u.1) z - V.omega u.1 z + V.omega (B.toFun u.2) z - V.omega u.2 z = 0 := by
  have := congrArg (fun t => V.omega t z) h
  simp only [smSub, V.omega_add_left, V.omega_neg_left, om_zero_left] at this
  linarith

theorem invOm (A : SymplecticAuto V) (a b : V.Carrier) :
    V.omega (A.invFun a) (A.invFun b) = V.omega a b := (autoInv A).map_omega a b

end OMA.P_mo_63484

/-- Expand the Meyer form by bi-additivity; kernel equations paired with ω give linear identities among ω-values, closed by linarith with skewness and invariance. -/
theorem OMA.solution : type_of% @OMA.S_mo_63484.main := by
  open OMA.S_mo_63484 OMA.P_mo_63484 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V A B u v hu hv
    obtain ⟨x1, y1⟩ := u
    obtain ⟨x2, y2⟩ := v
    simp only [meyerForm, smSub, V.omega_add_left, V.omega_add_right, V.omega_neg_left,
      V.omega_neg_right]
    have a1 := kerR hv x1
    have a2 := kerR hv (A.invFun x1)
    have a3 := kerL hu y2
    have a4 := kerL hu (B.toFun y2)
    have a5 := kerR hu x2
    have i1 := invOm A x1 x2
    have i2 := B.map_omega y1 y2
    have s1 := V.omega_skew x2 (A.invFun x1)
    have s2 := V.omega_skew x2 x1
    have s3 := V.omega_skew y2 y1
    have s4 := V.omega_skew y2 (B.toFun y1)
    simp only at a1 a2 a3 a4 a5
    linarith
  · intro V B u₁ u₂ v₁ v₂
    constructor
    · simp only [meyerForm, smSub, V.omega_add_left, V.omega_add_right, V.omega_neg_left,
        V.omega_neg_right, B.map_add]
      ring
    · simp only [meyerForm, smSub, V.omega_add_left, V.omega_add_right, V.omega_neg_left,
        V.omega_neg_right, B.map_add]
      ring
  · intro V P A B u v hu
    obtain ⟨x1, y1⟩ := u
    obtain ⟨x2, y2⟩ := v
    constructor
    · show V.add (smSub V (P.toFun (A.invFun (P.invFun (P.toFun x1)))) (P.toFun x1))
        (smSub V (P.toFun (B.toFun (P.invFun (P.toFun y1)))) (P.toFun y1)) = V.zero
      rw [P.left_inv, P.left_inv]
      unfold smSub
      rw [← P_neg, ← P_neg, ← P.map_add, ← P.map_add, ← P.map_add]
      unfold InMeyerKernel smSub at hu
      rw [hu, P_zero]
    · show V.omega (V.add (P.toFun x1) (P.toFun y1))
        (V.add (P.toFun y2) (V.neg (P.toFun (B.toFun (P.invFun (P.toFun y2)))))) = _
      rw [P.left_inv, ← P_neg, ← P.map_add, ← P.map_add, P.map_omega]
      rfl
  · intro V A B u v hu hv
    obtain ⟨x1, y1⟩ := u
    obtain ⟨x2, y2⟩ := v
    constructor
    · show V.add (smSub V (B.toFun y1) y1) (smSub V (A.invFun x1) x1) = V.zero
      rw [V.add_comm]; exact hu
    · show V.omega (V.add y1 x1) (smSub V x2 (A.invFun x2)) = -meyerForm B (x1, y1) (x2, y2)
      simp only [meyerForm, smSub, V.omega_add_left, V.omega_add_right, V.omega_neg_left,
        V.omega_neg_right]
      have a1 := kerR hv x1
      have a2 := kerR hv y1
      simp only at a1 a2
      linarith
  · intro V A B u v
    obtain ⟨x1, y1⟩ := u
    obtain ⟨x2, y2⟩ := v
    refine ⟨fun hv => ?_, ?_, fun hu => ?_⟩
    · simp only [meyerForm, smSub, V.omega_add_left, V.omega_add_right, V.omega_neg_left,
        V.omega_neg_right]
      have a1 := kerR hv x1
      have a2 := kerR hv y1
      simp only [autoId] at a1 a2
      linarith
    · show V.omega (V.add x1 y1) (V.add y2 (V.neg y2)) = 0
      rw [V.add_neg, om_zero_right]
    · show V.omega (V.add x1 y1) (V.add y2 (V.neg (A.invFun y2))) = 0
      simp only [V.omega_add_left, V.omega_add_right, V.omega_neg_right]
      have a1 := kerL hu (A.invFun y2)
      have i1 := invOm A x1 y2
      have i2 := invOm A y1 y2
      simp only [autoInv] at a1
      linarith
  · intro V₁ V₂ B₁ B₂ x₁ y₁ x₂ y₂ x₁' y₁' x₂' y₂'
    rfl
