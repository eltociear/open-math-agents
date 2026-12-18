import OMAStatements.S_mo_423490
import Mathlib

namespace OMA.P_mo_423490
open OMA.S_mo_423490

def isoRefl (R : FusionRing) : FusionRingIso R R where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_unit := rfl
  map_dual _ := rfl
  map_N _ _ _ := rfl

def isoSymm {R S : FusionRing} (e : FusionRingIso R S) : FusionRingIso S R where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_unit := by rw [← e.map_unit, e.left_inv]
  map_dual j := by
    have h := e.map_dual (e.invFun j)
    rw [e.right_inv] at h
    rw [← h, e.left_inv]
  map_N i j k := by
    rw [← e.map_N, e.right_inv, e.right_inv, e.right_inv]

def isoTrans {R S T : FusionRing} (e : FusionRingIso R S) (f : FusionRingIso S T) :
    FusionRingIso R T where
  toFun := f.toFun ∘ e.toFun
  invFun := e.invFun ∘ f.invFun
  left_inv i := by simp [f.left_inv, e.left_inv]
  right_inv j := by simp [f.right_inv, e.right_inv]
  map_unit := by simp [e.map_unit, f.map_unit]
  map_dual i := by simp [e.map_dual, f.map_dual]
  map_N i j k := by simp [e.map_N, f.map_N]

theorem ge_symm {R S : FusionRing} (h : GrothendieckEquiv R S) : GrothendieckEquiv S R :=
  let ⟨e⟩ := h; ⟨isoSymm e⟩

theorem ge_trans {R S T : FusionRing} (h : GrothendieckEquiv R S) (h' : GrothendieckEquiv S T) :
    GrothendieckEquiv R T :=
  let ⟨e⟩ := h; let ⟨f⟩ := h'; ⟨isoTrans e f⟩

theorem comm_of_iso {R S : FusionRing} (e : FusionRingIso R S) (h : OMA.S_mo_423490.IsCommutative R) :
    OMA.S_mo_423490.IsCommutative S := by
  intro i j k
  rw [← (isoSymm e).map_N, ← (isoSymm e).map_N, h]

theorem comm_of_ge {R S : FusionRing} (e : GrothendieckEquiv R S) (h : OMA.S_mo_423490.IsCommutative R) :
    OMA.S_mo_423490.IsCommutative S := let ⟨e⟩ := e; comm_of_iso e h

theorem rank_eq {R S : FusionRing} (e : GrothendieckEquiv R S) : R.rank = S.rank := by
  obtain ⟨e⟩ := e
  have := Fintype.card_congr (⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩ : Fin R.rank ≃ Fin S.rank)
  simpa using this

theorem trans_left {S : FusionCatSystem} {R₁ R₂ : FusionRing} (h : CatMoritaEquivTrans S R₁ R₂) :
    ∃ C : S.Cat, IsCategorification S C R₁ := by
  induction h with
  | single h => obtain ⟨C₁, _, h1, _, _⟩ := h; exact ⟨C₁, h1⟩
  | trans _ _ ih _ => exact ih

theorem trans_right {S : FusionCatSystem} {R₁ R₂ : FusionRing} (h : CatMoritaEquivTrans S R₁ R₂) :
    ∃ C : S.Cat, IsCategorification S C R₂ := by
  induction h with
  | single h => obtain ⟨_, C₂, _, h2, _⟩ := h; exact ⟨C₂, h2⟩
  | trans _ _ _ ih => exact ih

theorem one_symm {S : FusionCatSystem} {R₁ R₂ : FusionRing} (h : CatMoritaEquivOne S R₁ R₂) :
    CatMoritaEquivOne S R₂ R₁ := by
  obtain ⟨C₁, C₂, h1, h2, h3⟩ := h
  exact ⟨C₂, C₁, h2, h1, S.morita_symm h3⟩

theorem trans_symm {S : FusionCatSystem} {R₁ R₂ : FusionRing} (h : CatMoritaEquivTrans S R₁ R₂) :
    CatMoritaEquivTrans S R₂ R₁ := by
  induction h with
  | single h => exact .single (one_symm h)
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

theorem snr_noncomm (S : FusionCatSystem) (R : FusionRing) (h : IsStronglyNoncommRing S R) :
    ¬ OMA.S_mo_423490.IsCommutative R := by
  intro hc
  obtain ⟨⟨C, hC⟩, h2⟩ := h
  exact h2 C hC C (S.morita_refl C) (comm_of_ge (ge_symm hC) hc)

theorem tsnr_snr (S : FusionCatSystem) (R : FusionRing) (h : IsTransStronglyNoncommRing S R) :
    IsStronglyNoncommRing S R := by
  obtain ⟨hex, hall⟩ := h
  refine ⟨hex, fun C hC D hCD => hall _ (.single ⟨C, D, hC, ⟨isoRefl _⟩, hCD⟩)⟩

theorem tsnr_inv (S : FusionCatSystem) (R₁ R₂ : FusionRing) (h : CatMoritaEquivTrans S R₁ R₂) :
    IsTransStronglyNoncommRing S R₁ → IsTransStronglyNoncommRing S R₂ := by
  rintro ⟨_, hall⟩
  exact ⟨trans_right h, fun R' h' => hall R' (.trans h h')⟩

/-! Concrete groups. -/

def d3mul (a b : Fin 6) : Fin 6 :=
  ⟨(if a.val / 3 = 0 then (a.val % 3 + b.val % 3) % 3 else (a.val % 3 + 3 - b.val % 3) % 3)
    + 3 * ((a.val / 3 + b.val / 3) % 2), by split <;> omega⟩

def d3inv (a : Fin 6) : Fin 6 :=
  ⟨if a.val / 3 = 0 then (3 - a.val % 3) % 3 else a.val, by split <;> omega⟩

def D3 : FinGroup where
  order := 6
  e := 0
  mul := d3mul
  inv := d3inv
  mul_assoc := by decide +kernel
  e_mul := by decide +kernel
  mul_e := by decide +kernel
  inv_mul := by decide +kernel
  mul_inv := by decide +kernel

def d4mul (a b : Fin 8) : Fin 8 :=
  ⟨(if a.val / 4 = 0 then (a.val % 4 + b.val % 4) % 4 else (a.val % 4 + 4 - b.val % 4) % 4)
    + 4 * ((a.val / 4 + b.val / 4) % 2), by split <;> omega⟩

def d4inv (a : Fin 8) : Fin 8 :=
  ⟨if a.val / 4 = 0 then (4 - a.val % 4) % 4 else a.val, by split <;> omega⟩

def D4 : FinGroup where
  order := 8
  e := 0
  mul := d4mul
  inv := d4inv
  mul_assoc := by decide +kernel
  e_mul := by decide +kernel
  mul_e := by decide +kernel
  inv_mul := by decide +kernel
  mul_inv := by decide +kernel

def G1 : FinGroup where
  order := 1
  e := 0
  mul _ _ := 0
  inv _ := 0
  mul_assoc := by decide
  e_mul := by decide
  mul_e := by decide
  inv_mul := by decide
  mul_inv := by decide

def repN : Fin 3 → Fin 3 → Fin 3 → Nat :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]],
    ![![0, 0, 1], ![0, 0, 1], ![1, 1, 1]]]

def RepS3 : FusionRing where
  rank := 3
  unit := 0
  dual := id
  N := repN
  dual_invol := by decide +kernel
  dual_unit := rfl
  mul_unit_left := by decide +kernel
  mul_unit_right := by decide +kernel
  assoc := by decide +kernel
  duality_unit := by decide +kernel
  frobenius_left := by decide +kernel
  frobenius_right := by decide +kernel

theorem group_comm (G : FinGroup) :
    OMA.S_mo_423490.IsCommutative (groupFusionRing G) ↔ IsAbelian G := by
  change (∀ i j k : Fin G.order, (if G.mul i j = k then 1 else 0) = (if G.mul j i = k then (1 : Nat) else 0)) ↔ _
  constructor
  · intro h a b
    have := h a b (G.mul a b)
    rw [if_pos rfl] at this
    by_contra hne
    rw [if_neg (Ne.symm hne)] at this
    exact absurd this (by decide)
  · intro h i j k
    rw [h i j]

def Sys : FusionCatSystem where
  Cat := Fin 4
  grothendieck := ![groupFusionRing D4, groupFusionRing D3, groupFusionRing D3, groupFusionRing G1]
  MoritaEquiv x y := x.val / 2 = y.val / 2
  morita_refl _ := rfl
  morita_symm h := h.symm
  morita_trans h h' := h.trans h'

theorem cat_R1 (c : Fin 4) (h : IsCategorification Sys c (groupFusionRing D4)) : c = 0 := by
  have hr : (Sys.grothendieck c).rank = 8 := rank_eq h
  clear h
  revert hr
  revert c
  decide

theorem cat_R3 (c : Fin 4) (h : IsCategorification Sys c (groupFusionRing G1)) : c = 3 := by
  have hr : (Sys.grothendieck c).rank = 1 := rank_eq h
  clear h
  revert hr
  revert c
  decide

theorem nc_D4 : ¬ OMA.S_mo_423490.IsCommutative (groupFusionRing D4) := by
  rw [group_comm]; intro h; exact absurd (h (1 : Fin 8) (4 : Fin 8)) (by decide +kernel)

theorem nc_D3 : ¬ OMA.S_mo_423490.IsCommutative (groupFusionRing D3) := by
  rw [group_comm]; intro h; exact absurd (h (1 : Fin 6) (3 : Fin 6)) (by decide +kernel)

theorem c_G1 : OMA.S_mo_423490.IsCommutative (groupFusionRing G1) := by
  rw [group_comm]; intro a b; rfl

end OMA.P_mo_423490

open OMA.S_mo_423490 OMA.P_mo_423490 in
/-- Iso/Morita bookkeeping lemmas plus a 4-category system over Z[D4], Z[S3], Z[S3], Z[1]. -/
theorem OMA.solution : type_of% @OMA.S_mo_423490.main := by
  refine ⟨group_comm, ⟨D3, nc_D3⟩, ⟨RepS3, rfl, by show ∀ i j k : Fin 3, repN i j k = repN j i k; decide +kernel, ⟨(2 : Fin 3), rfl, rfl⟩⟩,
    ?_, ?_, snr_noncomm, ?_, ?_, tsnr_snr, ?_, ?_⟩
  · intro S C D hCD
    constructor
    · intro h E hE; exact h E (S.morita_trans hCD hE)
    · intro h E hE; exact h E (S.morita_trans (S.morita_symm hCD) hE)
  · intro S R₁ R₂ hR
    constructor
    · rintro ⟨⟨C, hC⟩, h2⟩
      exact ⟨⟨C, ge_trans hC hR⟩, fun C hC => h2 C (ge_trans hC (ge_symm hR))⟩
    · rintro ⟨⟨C, hC⟩, h2⟩
      exact ⟨⟨C, ge_trans hC (ge_symm hR)⟩, fun C hC => h2 C (ge_trans hC hR)⟩
  · intro S G Cvec Crep _ hcomm hM ⟨_, h2⟩
    exact h2 Cvec ‹_› Crep hM hcomm
  · intro S R₁ R₂ h
    exact ⟨tsnr_inv S R₁ R₂ h, tsnr_inv S R₂ R₁ (trans_symm h)⟩
  · intro S
    constructor
    · intro hinv R
      refine ⟨fun h => ⟨h.1, fun R' h' => ?_⟩, tsnr_snr S R⟩
      have key : ∀ R₁ R₂, CatMoritaEquivTrans S R₁ R₂ →
          IsStronglyNoncommRing S R₁ → IsStronglyNoncommRing S R₂ := by
        intro R₁ R₂ ht
        induction ht with
        | single h1 => exact (hinv _ _ h1).1
        | trans _ _ ih1 ih2 => exact fun x => ih2 (ih1 x)
      exact snr_noncomm S R' (key R R' h' h)
    · intro hiff R₁ R₂ h1
      constructor
      · intro h; exact (hiff R₂).2 (tsnr_inv S R₁ R₂ (.single h1) ((hiff R₁).1 h))
      · intro h; exact (hiff R₁).2 (tsnr_inv S R₂ R₁ (.single (one_symm h1)) ((hiff R₂).1 h))
  · have hsnc1 : IsStronglyNoncommCat Sys (1 : Fin 4) := by
      intro D hD
      rcases D with ⟨_ | _ | d, hd⟩
      · exact nc_D4
      · exact nc_D3
      · exfalso; change 1 / 2 = (d + 2) / 2 at hD; omega
    have hnsnc2 : ¬ IsStronglyNoncommCat Sys (2 : Fin 4) := fun h => h (3 : Fin 4) rfl c_G1
    have one12 : CatMoritaEquivOne Sys (groupFusionRing D4) (groupFusionRing D3) :=
      ⟨(0 : Fin 4), (1 : Fin 4), ⟨isoRefl _⟩, ⟨isoRefl _⟩, rfl⟩
    have one23 : CatMoritaEquivOne Sys (groupFusionRing D3) (groupFusionRing G1) :=
      ⟨(2 : Fin 4), (3 : Fin 4), ⟨isoRefl _⟩, ⟨isoRefl _⟩, rfl⟩
    refine ⟨Sys, groupFusionRing D4, groupFusionRing D3, groupFusionRing G1, (1 : Fin 4), (2 : Fin 4),
      nc_D4, nc_D3, c_G1, ⟨isoRefl _⟩, hsnc1, ⟨isoRefl _⟩, hnsnc2, ?_, ?_, ?_, one12, one23, ?_⟩
    · refine ⟨⟨(0 : Fin 4), ⟨isoRefl _⟩⟩, fun C hC => ?_⟩
      obtain rfl := cat_R1 C hC
      intro D hD
      rcases D with ⟨_ | _ | d, hd⟩
      · exact nc_D4
      · exact nc_D3
      · exfalso; change 0 / 2 = (d + 2) / 2 at hD; omega
    · rintro ⟨_, h2⟩
      exact hnsnc2 (h2 (2 : Fin 4) ⟨isoRefl _⟩)
    · rintro ⟨_, h2⟩
      exact h2 _ (.trans (.single one12) (.single one23)) c_G1
    · rintro ⟨C₁, C₂, h1, h2, h3⟩
      rw [cat_R1 C₁ h1, cat_R3 C₂ h2] at h3
      exact (by decide : ¬ ((0 : Fin 4).val / 2 = (3 : Fin 4).val / 2)) h3
