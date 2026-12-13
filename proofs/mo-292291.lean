import OMAStatements.S_mo_292291
import Mathlib

namespace OMA.P_mo_292291
open OMA.S_mo_292291

variable {X P : Type} [AddCommGroup P] {deg : P → Int}

theorem degsub (hdeg : IsGradedPic deg) (a b : P) : deg (a - b) = deg a - deg b := by
  have h := hdeg (a - b) b
  rw [sub_add_cancel] at h
  omega

/-- The difference `ι(y) - ι(e)` as a degree-zero class. -/
def tinv (hdeg : IsGradedPic deg) (iota : X → PicOne deg) (e y : X) : PicZero deg :=
  ⟨(iota y).1 - (iota e).1, by rw [degsub hdeg, (iota y).2, (iota e).2]; rfl⟩

theorem tinv_val (hdeg : IsGradedPic deg) (iota : X → PicOne deg) (e y : X) :
    (tinv hdeg iota e y).1 = (iota y).1 - (iota e).1 := rfl

theorem zero_val (hdeg : IsGradedPic deg) : (picZeroZero hdeg).1 = 0 := rfl

theorem add_val (hdeg : IsGradedPic deg) (g1 g2 : PicZero deg) :
    (picZeroAdd hdeg g1 g2).1 = g1.1 + g2.1 := rfl

theorem act_val (hdeg : IsGradedPic deg) (iota : X → PicOne deg) (iotaInv : PicOne deg → X)
    (h : IsAbelJacobiIso deg iota iotaInv) (y : X) (g : PicZero deg) :
    (iota (picAction hdeg iota iotaInv y g)).1 = (iota y).1 + g.1 :=
  congrArg Subtype.val (h.2 _)

theorem iota_ext (iota : X → PicOne deg) (iotaInv : PicOne deg → X)
    (h : IsAbelJacobiIso deg iota iotaInv) (y1 y2 : X) (e : (iota y1).1 = (iota y2).1) : y1 = y2 := by
  have e' : iota y1 = iota y2 := Subtype.ext e
  rw [← h.1 y1, ← h.1 y2, e']

end OMA.P_mo_292291

open OMA.S_mo_292291 OMA.P_mo_292291

/-- Everything is transported through the bijection `ι : X ≃ Pic¹`: `ι(y · g) = ι(y) + g`, so each
identity reduces to an abelian-group identity in `P` after applying injectivity of `ι`. -/
theorem OMA.solution : type_of% @OMA.S_mo_292291.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X P _ deg hdeg iota iotaInv h
    have A := act_val hdeg iota iotaInv h
    have C := iota_ext iota iotaInv h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y
      apply C
      rw [A, zero_val, add_zero]
    · intro y g1 g2
      apply C
      rw [A, A, A, add_val, add_assoc]
    · refine ⟨fun q => (q.1, tinv hdeg iota q.1 q.2), ?_, ?_, ?_⟩
      · intro y1 y2
        exact ⟨rfl, rfl⟩
      · intro p
        obtain ⟨y, g⟩ := p
        refine Prod.ext rfl (Subtype.ext ?_)
        show (iota (picAction hdeg iota iotaInv y g)).1 - (iota y).1 = g.1
        rw [A]
        abel
      · intro q
        obtain ⟨y1, y2⟩ := q
        refine Prod.ext rfl (C _ _ ?_)
        show (iota (picAction hdeg iota iotaInv y1 (tinv hdeg iota y1 y2))).1 = (iota y2).1
        rw [A, tinv_val]
        abel
    · intro y1 y2
      refine ⟨tinv hdeg iota y1 y2, ?_, ?_⟩
      · apply C
        rw [A, tinv_val]
        abel
      · intro g' hg'
        apply Subtype.ext
        rw [tinv_val, ← hg', A]
        abel
    · intro act hact
      funext y g
      apply C
      rw [A]
      exact hact y g
  · intro X1 X2 P1 P2 _ _ deg1 deg2 hdeg1 hdeg2 iota1 iotaInv1 iota2 iotaInv2 fX fP h1 h2 hfP
      hcompat hiota y g g2
    have key : fX (picAction hdeg1 iota1 iotaInv1 y g) =
        picAction hdeg2 iota2 iotaInv2 (fX y) g2 := by
      apply iota_ext iota2 iotaInv2 h2
      rw [act_val hdeg2 iota2 iotaInv2 h2, hiota, hiota, act_val hdeg1 iota1 iotaInv1 h1, hfP]
    refine ⟨key, ?_⟩
    intro q
    exact Prod.ext rfl key
  · intro X P _ deg hdeg iota iotaInv h e
    have A := act_val hdeg iota iotaInv h
    have C := iota_ext iota iotaInv h
    refine ⟨tinv hdeg iota e, fun y1 y2 => picAction hdeg iota iotaInv y1 (tinv hdeg iota e y2),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      rfl
    · intro g
      apply Subtype.ext
      rw [tinv_val, A]
      abel
    · intro y
      apply C
      rw [A, tinv_val]
      abel
    · intro y1 y2
      rfl
    · intro y
      apply C
      rw [A, tinv_val]
      abel
    · intro y1 y2
      apply C
      rw [A, A, tinv_val, tinv_val]
      abel
    · intro y1 y2 y3
      apply C
      rw [A, A, A, tinv_val, tinv_val, tinv_val, A, tinv_val]
      abel
    · intro y
      refine ⟨picAction hdeg iota iotaInv e (tinv hdeg iota y e), ?_⟩
      apply C
      rw [A, tinv_val, A, tinv_val]
      abel
    · intro g1 g2
      apply C
      rw [A, A, add_val, tinv_val, A, A]
      abel
