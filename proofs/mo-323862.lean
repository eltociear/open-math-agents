import OMAStatements.S_mo_323862
import Mathlib
/- Diagram chase (snake lemma) with the hand-rolled group laws; lattice facts are divisibility arguments, using that q > 1 cannot divide 1. -/

namespace OMA.P_mo_323862
open OMA.S_mo_323862

theorem add_neg {M : Type} (G : AbGroup M) (a : M) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm]; exact G.add_left_neg a

theorem neg_unique {M : Type} (G : AbGroup M) {x y : M} (h : G.add x y = G.zero) : x = G.neg y := by
  calc x = G.add x G.zero := (G.add_zero x).symm
    _ = G.add x (G.add y (G.neg y)) := by rw [add_neg]
    _ = G.add (G.add x y) (G.neg y) := (G.add_assoc _ _ _).symm
    _ = G.neg y := by rw [h, G.zero_add]

theorem hom_neg {M₁ M₂ : Type} {G₁ : AbGroup M₁} {G₂ : AbGroup M₂} (f : AbHom G₁ G₂) (a : M₁) :
    f.toFun (G₁.neg a) = G₂.neg (f.toFun a) :=
  neg_unique G₂ (by rw [← f.map_add, G₁.add_left_neg, f.map_zero])

theorem eq_of_sub {M : Type} (G : AbGroup M) {q a : M} (h : G.add q (G.neg a) = G.zero) : q = a := by
  calc q = G.add q G.zero := (G.add_zero q).symm
    _ = G.add q (G.add (G.neg a) a) := by rw [G.add_left_neg]
    _ = G.add (G.add q (G.neg a)) a := (G.add_assoc _ _ _).symm
    _ = a := by rw [h, G.zero_add]

theorem not_dvd_one {q : Int} (hq : 1 < q) : ¬ IntDiv q 1 := by
  rintro ⟨k, hk⟩
  have h1 : q ∣ 1 := ⟨k, hk⟩
  have := Int.le_of_dvd one_pos h1
  omega

theorem snake {K₁ M₁ Q₁ K₂ M₂ Q₂ : Type} (D : TateIsogenyData K₁ M₁ Q₁ K₂ M₂ Q₂) :
    (∀ a b, D.fConn.toFun a = D.fConn.toFun b → a = b) ∧
    ((∀ k₂ : K₂, ∃ k₁ : K₁, D.fConn.toFun k₁ = k₂) ↔
      ((∀ q₁ a₁, D.fEt.toFun q₁ = D.fEt.toFun a₁ → q₁ = a₁) ∧
       (∀ m₂ : M₂, (∃ q₁ : Q₁, D.fEt.toFun q₁ = D.ses₂.proj.toFun m₂) →
         ∃ m₁ : M₁, D.fTot.toFun m₁ = m₂))) ∧
    ((∀ q₁ : Q₁, q₁ = D.ses₁.GQ.zero) → (∀ q₂ : Q₂, q₂ = D.ses₂.GQ.zero) →
      ((∀ k₂ : K₂, ∃ k₁ : K₁, D.fConn.toFun k₁ = k₂) ↔
       (∀ m₂ : M₂, ∃ m₁ : M₁, D.fTot.toFun m₁ = m₂))) := by
  have inj : ∀ a b, D.fConn.toFun a = D.fConn.toFun b → a = b := by
    intro a b h
    apply D.ses₁.incl_inj
    apply D.fTot_inj
    rw [D.comm_left, D.comm_left, h]
  -- an element of M₁ whose image lies in incl₂ (image of fConn) comes from K₁
  have back : (∀ k₂ : K₂, ∃ k₁ : K₁, D.fConn.toFun k₁ = k₂) → ∀ m : M₁,
      D.ses₂.proj.toFun (D.fTot.toFun m) = D.ses₂.GQ.zero → ∃ k₁, D.ses₁.incl.toFun k₁ = m := by
    intro hs m hm
    obtain ⟨k₂, hk₂⟩ := D.ses₂.exact_at_M _ hm
    obtain ⟨k₁, rfl⟩ := hs k₂
    refine ⟨k₁, D.fTot_inj _ _ ?_⟩
    rw [D.comm_left, hk₂]
  refine ⟨inj, ⟨fun hs => ⟨fun q a h => ?_, fun m₂ ⟨q₁, hq₁⟩ => ?_⟩, fun ⟨hinj, hco⟩ k₂ => ?_⟩, ?_⟩
  · -- fEt injective
    obtain ⟨m, hm⟩ := D.ses₁.proj_surj (D.ses₁.GQ.add q (D.ses₁.GQ.neg a))
    have hz : D.ses₂.proj.toFun (D.fTot.toFun m) = D.ses₂.GQ.zero := by
      rw [D.comm_right, hm, D.fEt.map_add, h, ← D.fEt.map_add, add_neg, D.fEt.map_zero]
    obtain ⟨k₁, hk₁⟩ := back hs m hz
    apply eq_of_sub D.ses₁.GQ
    rw [← hm, ← hk₁, D.ses₁.proj_incl]
  · -- cokernel condition
    obtain ⟨m₁', hm₁'⟩ := D.ses₁.proj_surj q₁
    set x := D.ses₂.GM.add m₂ (D.ses₂.GM.neg (D.fTot.toFun m₁')) with hx
    have hz : D.ses₂.proj.toFun x = D.ses₂.GQ.zero := by
      rw [hx, D.ses₂.proj.map_add, hom_neg, D.comm_right, hm₁', hq₁, add_neg]
    obtain ⟨k₂, hk₂⟩ := D.ses₂.exact_at_M _ hz
    obtain ⟨k₁, rfl⟩ := hs k₂
    refine ⟨D.ses₁.GM.add (D.ses₁.incl.toFun k₁) m₁', ?_⟩
    rw [D.fTot.map_add, D.comm_left, hk₂, hx, D.ses₂.GM.add_assoc, D.ses₂.GM.add_left_neg,
      D.ses₂.GM.add_zero]
  · -- converse
    obtain ⟨m₁, hm₁⟩ := hco (D.ses₂.incl.toFun k₂) ⟨D.ses₁.GQ.zero, by
      rw [D.fEt.map_zero, D.ses₂.proj_incl]⟩
    have h0 : D.ses₁.proj.toFun m₁ = D.ses₁.GQ.zero := by
      apply hinj
      rw [← D.comm_right, hm₁, D.ses₂.proj_incl, D.fEt.map_zero]
    obtain ⟨k₁, hk₁⟩ := D.ses₁.exact_at_M _ h0
    refine ⟨k₁, D.ses₂.incl_inj _ _ ?_⟩
    rw [← D.comm_left, hk₁, hm₁]
  · intro hQ₁ hQ₂
    constructor
    · intro hs m₂
      obtain ⟨m₁', hm₁'⟩ := D.ses₁.proj_surj D.ses₁.GQ.zero
      set x := D.ses₂.GM.add m₂ (D.ses₂.GM.neg (D.fTot.toFun m₁')) with hx
      have hz : D.ses₂.proj.toFun x = D.ses₂.GQ.zero := hQ₂ _
      obtain ⟨k₂, hk₂⟩ := D.ses₂.exact_at_M _ hz
      obtain ⟨k₁, rfl⟩ := hs k₂
      refine ⟨D.ses₁.GM.add (D.ses₁.incl.toFun k₁) m₁', ?_⟩
      rw [D.fTot.map_add, D.comm_left, hk₂, hx, D.ses₂.GM.add_assoc, D.ses₂.GM.add_left_neg,
        D.ses₂.GM.add_zero]
    · intro ht k₂
      obtain ⟨m₁, hm₁⟩ := ht (D.ses₂.incl.toFun k₂)
      obtain ⟨k₁, hk₁⟩ := D.ses₁.exact_at_M m₁ (hQ₁ _)
      refine ⟨k₁, D.ses₂.incl_inj _ _ ?_⟩
      rw [← D.comm_left, hk₁, hm₁]

end OMA.P_mo_323862

open OMA.S_mo_323862 OMA.P_mo_323862 in
theorem OMA.solution : type_of% @OMA.S_mo_323862.main := by
  refine ⟨fun D => snake D, fun q hq => ?_, fun g q hg hq => ?_⟩
  · have l2 : ∀ v, cmL2Split q v ↔ IntDiv q (v.1 - v.2) := by
      rintro ⟨a, b⟩
      constructor
      · rintro ⟨c, ⟨w1, w2⟩, ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩, hv⟩
        simp only [Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        exact ⟨k1 - k2, by simp only at hk1 hk2 ⊢; rw [hk1, hk2]; ring⟩
      · rintro ⟨k, hk⟩
        exact ⟨b, (q * k, 0), ⟨⟨k, rfl⟩, ⟨0, by simp⟩⟩, by simp only at hk ⊢; ext <;> simp <;> linarith⟩
    refine ⟨?_, l2, fun a => ?_, fun b => ⟨b, ?_⟩, fun a b h => h.2, fun v h => h.2,
      ⟨⟨0, by simp⟩, fun h => not_dvd_one hq h.1⟩⟩
    · rintro v ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
      rw [l2]; exact ⟨k1 - k2, by rw [hk1, hk2]; ring⟩
    · rw [l2]
      constructor
      · intro h; exact ⟨by simpa using h, ⟨0, by simp⟩⟩
      · intro h; simpa using h.1
    · rw [l2]; exact ⟨0, by simp⟩
  · refine ⟨?_, ⟨⟨1, (fun _ => 0, fun _ => 0), ⟨fun _ => ⟨0, by simp⟩, fun _ => ⟨0, by simp⟩⟩,
      fun _ => by simp [diagOnes], fun _ => by simp [diagOnes]⟩,
      fun h => not_dvd_one hq (h.1 ⟨0, hg⟩)⟩, fun u => ⟨?_, ?_⟩⟩
    · intro v hv
      exact ⟨0, v, hv, fun _ => by simp, fun _ => by simp⟩
    · rintro ⟨c, w, ⟨h1, h2⟩, e1, e2⟩
      refine ⟨fun i => ?_, fun _ => ⟨0, by simp⟩⟩
      obtain ⟨k1, hk1⟩ := h1 i
      obtain ⟨k2, hk2⟩ := h2 ⟨0, hg⟩
      have ea := e1 i
      have eb := e2 ⟨0, hg⟩
      simp only at ea eb
      refine ⟨k1 - k2, ?_⟩
      show u i = _
      rw [ea, hk1]
      have : c = -(q * k2) := by rw [← hk2]; linarith
      rw [this]; ring
    · intro h
      exact ⟨0, (u, fun _ => 0), h, fun _ => by simp, fun _ => by simp⟩
