import OMAStatements.S_mo_165521
import Mathlib

namespace OMA.P_mo_165521
open OMA.S_mo_165521

lemma mid_triv (S : UnboundedProjectiveComplementSystem) {K E F : S.ShU}
    (h : S.ShortExactU K E F) (q : Nat) (hK : IsTrivial (S.H q K))
    (hF : IsTrivial (S.H q F)) : IsTrivial (S.H q E) := by
  obtain ⟨i, p, δ, e1, e2, e3⟩ := S.les h
  intro x
  obtain ⟨a, rfl⟩ := ((e1 q) x).1 (hF _)
  rw [hK a, (i q).map_zero]

lemma right_triv (S : UnboundedProjectiveComplementSystem) {K E F : S.ShU}
    (h : S.ShortExactU K E F) (q : Nat) (hE : IsTrivial (S.H q E))
    (hK1 : IsTrivial (S.H (q + 1) K)) : IsTrivial (S.H q F) := by
  obtain ⟨i, p, δ, e1, e2, e3⟩ := S.les h
  intro x
  obtain ⟨e, he⟩ := ((e2 q) x).1 (hK1 _)
  rw [← he, hE e, (p q).map_zero]

lemma sum_triv (S : UnboundedProjectiveComplementSystem) (q : Nat)
    (hq : ∀ L, IsTrivial (S.H q (S.res (S.ofLineX L)))) (Ls : List S.LineX) :
    IsTrivial (S.H q (S.res (directSum S.zeroX S.oplusX (Ls.map S.ofLineX)))) := by
  induction Ls with
  | nil => simp only [List.map_nil, directSum]; rw [S.res_zero]; exact S.H_zero q
  | cons L Ls ih =>
    simp only [List.map_cons, directSum]
    rw [S.res_oplus]
    exact mid_triv S (S.biproduct_exactU _ _) q (hq L) ih

def T0 : AbGroup where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_neg_cancel := fun _ => rfl

def T2 : AbGroup where
  carrier := Bool
  zero := false
  add := xor
  neg := id
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  add_neg_cancel := by decide

def zh (A B : AbGroup) : AbHom A B := ⟨fun _ => B.zero, rfl, fun _ _ => (B.zero_add _).symm⟩

def ih (A : AbGroup) : AbHom A A := ⟨id, rfl, fun _ _ => rfl⟩

def Hb (_q : Nat) (b : Bool) : AbGroup := cond b T2 T0

lemma t0 : ∀ b : T0.carrier, b = T0.zero := fun _ => rfl

lemma exT {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) (hB : ∀ b : B.carrier, b = B.zero) :
    Exact f g := by
  intro b
  rw [hB b]
  exact ⟨fun _ => ⟨A.zero, f.map_zero⟩, fun _ => g.map_zero⟩

lemma exZI (A B : AbGroup) : Exact (zh A B) (ih B) := by
  intro b
  exact ⟨fun h => ⟨A.zero, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

lemma exIZ (A B : AbGroup) : Exact (ih A) (zh A B) := by
  intro b
  exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩

lemma lesB {K E F : Bool} (h : E = xor K F) :
    ∃ (i : ∀ q : Nat, AbHom (Hb q K) (Hb q E))
      (p : ∀ q : Nat, AbHom (Hb q E) (Hb q F))
      (δ : ∀ q : Nat, AbHom (Hb q F) (Hb (q + 1) K)),
      (∀ q : Nat, Exact (i q) (p q)) ∧
      (∀ q : Nat, Exact (p q) (δ q)) ∧
      (∀ q : Nat, Exact (δ q) (i (q + 1))) := by
  cases K <;> cases F <;> simp only [Bool.xor_false, Bool.false_xor, Bool.xor_true,
    Bool.true_xor, Bool.not_true] at h <;> subst h
  · exact ⟨fun _ => zh T0 T0, fun _ => zh T0 T0, fun _ => zh T0 T0,
      fun _ => exT _ _ t0, fun _ => exT _ _ t0, fun _ => exT _ _ t0⟩
  · exact ⟨fun _ => zh T0 T2, fun _ => ih T2, fun _ => zh T2 T0,
      fun _ => exZI _ _, fun _ => exIZ _ _, fun _ => exT _ _ t0⟩
  · exact ⟨fun _ => ih T2, fun _ => zh T2 T0, fun _ => zh T0 T2,
      fun _ => exIZ _ _, fun _ => exT _ _ t0, fun _ => exZI _ _⟩
  · exact ⟨fun _ => zh T2 T0, fun _ => zh T0 T2, fun _ => ih T2,
      fun _ => exT _ _ t0, fun _ => exZI _ _, fun _ => exIZ _ _⟩

def S0 : UnboundedProjectiveComplementSystem where
  ShX := Bool
  ShU := Bool
  LineX := Empty
  ofLineX := fun e => e.elim
  zeroX := false
  oplusX := xor
  ShortExactX := fun K E F => E = xor K F
  zeroU := false
  oplusU := xor
  ShortExactU := fun K E F => E = xor K F
  res := id
  res_zero := rfl
  res_oplus := fun _ _ => rfl
  res_exact := fun _ _ _ h => h
  extend := fun F => ⟨F, rfl⟩
  serre_gen := fun F => ⟨[], F, by cases F <;> rfl⟩
  biproduct_exactU := fun F G => by cases F <;> cases G <;> rfl
  H := Hb
  H_zero := fun _ _ => rfl
  les := fun h => lesB h

end OMA.P_mo_165521

open OMA.S_mo_165521 OMA.P_mo_165521 in
/-- Resolve F by restricting Serre's line-bundle presentation of an extension; the long exact
sequence gives descending vanishing and H^q(F) ≅ H^{q+1}(K); a Bool model with xor-sequences and
no line bundles has H^q(true) = Z/2 in all degrees. -/
theorem OMA.solution : type_of% @OMA.S_mo_165521.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro S ⟨d, hd⟩ q0 hL
    have step : ∀ q, q0 ≤ q → (∀ F, IsTrivial (S.H (q + 1) F)) → ∀ F, IsTrivial (S.H q F) := by
      intro q hq hnext F
      obtain ⟨Ft, rfl⟩ := S.extend F
      obtain ⟨Ls, Kt, hs⟩ := S.serre_gen Ft
      exact right_triv S (S.res_exact _ _ _ hs) q (sum_triv S q (hL q hq) Ls) (hnext _)
    have key : ∀ j q, q0 ≤ q → d < q + j → ∀ F, IsTrivial (S.H q F) := by
      intro j
      induction j with
      | zero => intro q _ h F; exact hd q (by omega) F
      | succ j ihj => intro q hq h; exact step q hq (ihj (q + 1) (by omega) (by omega))
    intro q hq F
    exact key (d + 1) q hq (by omega) F
  · intro S hL q hq F
    obtain ⟨Ft, rfl⟩ := S.extend F
    obtain ⟨Ls, Kt, hs⟩ := S.serre_gen Ft
    obtain ⟨i, p, δ, e1, e2, e3⟩ := S.les (S.res_exact _ _ _ hs)
    have hE : ∀ r, 1 ≤ r →
        IsTrivial (S.H r (S.res (directSum S.zeroX S.oplusX (Ls.map S.ofLineX)))) :=
      fun r hr => sum_triv S r (hL r hr) Ls
    refine ⟨S.res Kt, δ q, ?_, ?_⟩
    · intro x y hxy
      have h0 : (δ q).toFun ((S.H q (S.res Ft)).add x ((S.H q (S.res Ft)).neg y)) =
          (S.H (q + 1) (S.res Kt)).zero := by
        rw [(δ q).map_add, hxy, ← (δ q).map_add, (S.H q (S.res Ft)).add_neg_cancel,
          (δ q).map_zero]
      obtain ⟨e, he⟩ := ((e2 q) _).1 h0
      rw [hE q hq e, (p q).map_zero] at he
      calc x = (S.H q (S.res Ft)).add x (S.H q (S.res Ft)).zero :=
            ((S.H q (S.res Ft)).add_zero x).symm
        _ = (S.H q (S.res Ft)).add x
            ((S.H q (S.res Ft)).add ((S.H q (S.res Ft)).neg y) y) := by
          rw [(S.H q (S.res Ft)).add_comm ((S.H q (S.res Ft)).neg y) y,
            (S.H q (S.res Ft)).add_neg_cancel]
        _ = (S.H q (S.res Ft)).add ((S.H q (S.res Ft)).add x ((S.H q (S.res Ft)).neg y)) y :=
          ((S.H q (S.res Ft)).add_assoc _ _ _).symm
        _ = y := by rw [← he, (S.H q (S.res Ft)).zero_add]
    · intro z
      exact ((e3 q) z).1 (hE (q + 1) (by omega) _)
  · refine ⟨S0, fun q _ L => L.elim, true, fun q _ h => ?_⟩
    have := h true
    exact Bool.noConfusion this
