import OMAStatements.S_mo_487024
import Mathlib

namespace OMA.P_mo_487024

open OMA.S_mo_487024

theorem part1 {K G Rmod Emod Pmod : Type} [Field K]
    [AddCommGroup Emod] [Module K Emod]
    [AddCommGroup Pmod] [Module K Pmod]
    (actE : G → Emod → Emod) (actP : G → Pmod → Pmod)
    (i : Rmod → Emod) (p : Emod → Pmod) (zE : Emod → Emod) (lam mu : K)
    (hpa : ∀ e₁ e₂, p (e₁ + e₂) = p e₁ + p e₂)
    (hps : ∀ c : K, ∀ e, p (c • e) = c • p e)
    (hpg : ∀ g e, p (actE g e) = actP g (p e))
    (hga : ∀ g e₁ e₂, actE g (e₁ + e₂) = actE g e₁ + actE g e₂)
    (hgs : ∀ g, ∀ c : K, ∀ e, actE g (c • e) = c • actE g e)
    (hsurj : ∀ x, ∃ e, p e = x)
    (hker : ∀ e, p e = 0 → ∃ y, i y = e)
    (hza : ∀ e₁ e₂, zE (e₁ + e₂) = zE e₁ + zE e₂)
    (hzs : ∀ c : K, ∀ e, zE (c • e) = c • zE e)
    (hzg : ∀ g e, zE (actE g e) = actE g (zE e))
    (hzi : ∀ y, zE (i y) = lam • i y)
    (hpz : ∀ e, p (zE e) = mu • p e)
    (hne : lam ≠ mu) :
      ((∀ e₁ e₂, centralProj zE lam mu (e₁ + e₂) =
          centralProj zE lam mu e₁ + centralProj zE lam mu e₂) ∧
        (∀ c : K, ∀ e, centralProj zE lam mu (c • e) = c • centralProj zE lam mu e) ∧
        (∀ g e, centralProj zE lam mu (actE g e) = actE g (centralProj zE lam mu e)) ∧
        (∀ y, centralProj zE lam mu (i y) = 0) ∧
        (∀ e, p (centralProj zE lam mu e) = p e) ∧
        (∀ e, zE (zE e - mu • e) - lam • (zE e - mu • e) = 0) ∧
        (∀ e, centralProj zE lam mu (centralProj zE lam mu e) = centralProj zE lam mu e)) ∧
      (∃ s : Pmod → Emod,
        (∀ x, p (s x) = x) ∧
        (∀ x₁ x₂, s (x₁ + x₂) = s x₁ + s x₂) ∧
        (∀ c : K, ∀ x, s (c • x) = c • s x) ∧
        (∀ g x, s (actP g x) = actE g (s x))) := by
  let P : Emod →+ Pmod := AddMonoidHom.mk' p hpa
  let Z : Emod →+ Emod := AddMonoidHom.mk' zE hza
  have hpsub : ∀ a b, p (a - b) = p a - p b := fun a b => P.map_sub a b
  have hzsub : ∀ a b, zE (a - b) = zE a - zE b := fun a b => Z.map_sub a b
  have hgsub : ∀ g a b, actE g (a - b) = actE g a - actE g b := fun g a b =>
    (AddMonoidHom.mk' (actE g) (hga g)).map_sub a b
  have hml : mu - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have Tdef : ∀ e, centralProj zE lam mu e = (mu - lam)⁻¹ • (zE e - lam • e) := fun e => rfl
  have Tadd : ∀ e₁ e₂, centralProj zE lam mu (e₁ + e₂) =
      centralProj zE lam mu e₁ + centralProj zE lam mu e₂ := by
    intro a b; simp only [Tdef, hza]; module
  have Tsmul : ∀ c : K, ∀ e, centralProj zE lam mu (c • e) = c • centralProj zE lam mu e := by
    intro c e; simp only [Tdef, hzs]; module
  have Tg : ∀ g e, centralProj zE lam mu (actE g e) = actE g (centralProj zE lam mu e) := by
    intro g e; simp only [Tdef, hzg, hgs, hgsub]
  have Ti : ∀ y, centralProj zE lam mu (i y) = 0 := by
    intro y; simp [Tdef, hzi]
  have Tp : ∀ e, p (centralProj zE lam mu e) = p e := by
    intro e; rw [Tdef, hps, hpsub, hpz, hps, ← sub_smul, smul_smul, inv_mul_cancel₀ hml, one_smul]
  have Tsub : ∀ a b, centralProj zE lam mu (a - b) =
      centralProj zE lam mu a - centralProj zE lam mu b := by
    intro a b
    have := Tadd (a - b) b
    rw [sub_add_cancel] at this
    rw [this]; abel
  have Tker : ∀ e, p e = 0 → centralProj zE lam mu e = 0 := by
    intro e he; obtain ⟨y, rfl⟩ := hker e he; exact Ti y
  have Twd : ∀ a b, p a = p b → centralProj zE lam mu a = centralProj zE lam mu b := by
    intro a b h
    have := Tker (a - b) (by rw [hpsub, h, sub_self])
    rw [Tsub] at this; exact sub_eq_zero.mp this
  refine ⟨⟨Tadd, Tsmul, Tg, Ti, Tp, ?_, ?_⟩, ?_⟩
  · intro e
    obtain ⟨y, hy⟩ := hker (zE e - mu • e) (by rw [hpsub, hpz, hps, sub_self])
    rw [← hy, hzi, sub_self]
  · intro e
    have := Twd (centralProj zE lam mu e) e (Tp e)
    exact this
  · choose sec hsec using hsurj
    refine ⟨fun x => centralProj zE lam mu (sec x), ?_, ?_, ?_, ?_⟩
    · intro x; rw [Tp, hsec]
    · intro x₁ x₂
      rw [← Tadd]; apply Twd; rw [hpa, hsec, hsec, hsec]
    · intro c x
      rw [← Tsmul]; apply Twd; rw [hps, hsec, hsec]
    · intro g x
      rw [← Tg]; apply Twd; rw [hpg, hsec, hsec]

end OMA.P_mo_487024

/-- Central projector T kills im i and fixes p; section = T ∘ (any preimage); Vieta for part 2; y=1 for part 3. -/
theorem OMA.solution : type_of% @OMA.S_mo_487024.main := by
  refine ⟨fun actE actP i p zE lam mu => OMA.P_mo_487024.part1 actE actP i p zE lam mu, ?_, ?_⟩
  · intro K _ a₁ a₂ b₁ b₂
    constructor
    · rintro ⟨h1, h2⟩
      have h : (a₁ - b₁) * (a₁ - b₂) = 0 := by
        have : a₂ = b₁ + b₂ - a₁ := by rw [← h1]; ring
        subst this; linear_combination (-1 : K) * h2
      rcases mul_eq_zero.mp h with h | h
      · left; refine ⟨sub_eq_zero.mp h, ?_⟩
        have := sub_eq_zero.mp h; subst this; linear_combination h1
      · right; refine ⟨sub_eq_zero.mp h, ?_⟩
        have := sub_eq_zero.mp h; subst this; linear_combination h1
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact ⟨add_comm _ _, mul_comm _ _⟩
  · intro K _ lam
    refine ⟨fun x => by simp [OMA.S_mo_487024.jordanAction], fun v => rfl, ?_⟩
    rintro ⟨s, h1, h2⟩
    have := congrArg Prod.fst (h2 1)
    simp only [OMA.S_mo_487024.jordanAction, h1] at this
    exact one_ne_zero (by linear_combination this)
