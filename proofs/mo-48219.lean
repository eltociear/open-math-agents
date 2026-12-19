import OMAStatements.S_mo_48219
import Mathlib

open OMA.S_mo_48219 in
/-- Unfold the colored Lie axioms: ε(0,a)=1 from bimultiplicativity and invertibility gives the hybrid algebra, and the cocycle twist identities are scalar identities proved by linear combination of the cocycle and inverse relations. -/
theorem OMA.solution : type_of% @OMA.S_mo_48219.main := by
  intro k Γ L _ _ _ _ H ε br hε hL
  obtain ⟨he1, he2, he3⟩ := hε
  obtain ⟨⟨hz, hadd, hsm⟩, bl1, bl2, bs1, bs2, hgr, hanti, hjac⟩ := hL
  have e0 : ∀ a : Γ, ε 0 a = 1 := by
    intro a
    have h := he1 0 0 a
    rw [add_zero] at h
    linear_combination (1 - ε 0 a) * he3 0 a - ε a 0 * h
  have e0' : ∀ a : Γ, ε a 0 = 1 := by
    intro a
    have h := he2 a 0 0
    rw [add_zero] at h
    linear_combination (1 - ε a 0) * he3 a 0 - ε 0 a * h
  have e00 : ε 0 0 = 1 := e0 0
  refine ⟨⟨fun a => ⟨e0 a, e0' a⟩, fun a => he3 a a, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b
    rw [he1, he2, he2]
    linear_combination (ε a a * ε b b) * he3 a b
  · intro x y hx hy
    have := hgr 0 0 x y hx hy
    rwa [add_zero] at this
  · intro x y hx hy
    rw [hanti 0 0 x y hx hy, e00, one_smul]
  · intro x y z hx hy hz
    have := hjac 0 0 x y z hx hy
    rwa [e00, one_smul] at this
  · intro a x v hx hv
    have := hgr 0 a x v hx hv
    rwa [zero_add] at this
  · intro a x y v hx hy hv
    have := hjac 0 0 x y v hx hy
    rw [e00, one_smul] at this
    rw [this]; abel
  · intro a b x u v hx hu hv
    have := hjac 0 a x u v hx hu
    rwa [e0 a, one_smul] at this
  · rintro σ σInv ⟨hσ, hcoc⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a
      simp only [twistedFactor]
      linear_combination ε a a * hσ a a
    · intro a b
      simp only [twistedFactor]
      linear_combination (σ a b * σInv a b * (σ b a * σInv b a)) * he3 a b +
        (σ b a * σInv b a) * hσ a b + hσ b a
    · intro a b x y hx hy
      exact hsm _ _ _ (hgr a b x y hx hy)
    · intro a b x y hx hy
      simp only [twistedBr, twistedFactor]
      rw [hanti a b x y hx hy]
      simp only [smul_neg, smul_smul]
      congr 2
      linear_combination (-(σ a b * ε a b)) * hσ b a
    · intro a b c x y z hx hy hz
      simp only [twistedBr, twistedFactor]
      simp only [bs1, bs2, smul_smul]
      rw [hjac a b x y z hx hy]
      simp only [smul_add, smul_smul]
      have h1 := hcoc a b c
      have h2 := hcoc b a c
      rw [add_comm b a] at h2
      congr 1
      · congr 1
        linear_combination -h1
      · congr 1
        linear_combination ε a b * (-h1 + σ a b * σInv b a * h2 - σ a b * σ (a + b) c * hσ b a)
    · intro h0 a x v
      simp only [twistedBr]
      rw [h0 a, one_smul]
  · intro σ σInv hm1 hm2 hinv
    have hInv1 : ∀ a b c : Γ, σInv c (a + b) = σInv c a * σInv c b := by
      intro a b c
      linear_combination (-(σInv c (a + b))) * ((σ c b * σInv c b) * hinv c a + hinv c b) +
        (σInv c a * σInv c b) * hinv c (a + b) -
        (σInv c (a + b) * σInv c a * σInv c b) * hm2 c a b
    have hInv2 : ∀ a b c : Γ, σInv (a + b) c = σInv a c * σInv b c := by
      intro a b c
      linear_combination (-(σInv (a + b) c)) * ((σ b c * σInv b c) * hinv a c + hinv b c) +
        (σInv a c * σInv b c) * hinv (a + b) c -
        (σInv (a + b) c * σInv a c * σInv b c) * hm1 a b c
    refine ⟨⟨hinv, fun a b c => by rw [hm1 a b c, hm2 a b c]; ring⟩, ?_, ?_, ?_⟩
    · intro a b c
      simp only [twistedFactor]
      rw [he1 a b c, hm1 a b c, hInv1 a b c]; ring
    · intro a b c
      simp only [twistedFactor]
      rw [he2 a b c, hm2 a b c, hInv2 b c a]; ring
    · intro a b
      simp only [twistedFactor]
      linear_combination (σ a b * σInv a b * (σ b a * σInv b a)) * he3 a b +
        (σ b a * σInv b a) * hinv a b + hinv b a
