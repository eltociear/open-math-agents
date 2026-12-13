import OMAStatements.S_mo_421866
import Mathlib

namespace OMA.P_mo_421866
open OMA.S_mo_421866

lemma tate_ext {p : ℕ} {A : Type} [AddCommGroup A] (x y : TateModule p A)
    (h : ∀ n, x.seq n = y.seq n) : x = y := by
  cases x; cases y
  simp only [TateModule.mk.injEq]
  funext n; exact h n

lemma iter {p : ℕ} {A : Type} [AddCommGroup A] (x : TateModule p A) (m n : ℕ) :
    (p ^ m) • x.seq (n + m) = x.seq n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_smul, ← add_assoc, x.compat, ih]

lemma charfix {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [DistribMulAction G V] (c : kˣ) (hc : c ≠ 1) (w : V) (h : ((c : k) - 1) • w = 0) : w = 0 := by
  rcases smul_eq_zero.mp h with h | h
  · exact absurd (Units.ext (by simpa using sub_eq_zero.mp h)) hc
  · exact h

end OMA.P_mo_421866

open OMA.S_mo_421866 OMA.P_mo_421866 in
/-- Tate sequences are recovered from deeper terms by multiplying by p-powers, so bounded fixed torsion kills fixed sequences; a fixed vector in a subspace with a nontrivial character is zero; the example is the scalar action of the units of Q on Q x Q. -/
theorem OMA.solution : type_of% @OMA.S_mo_421866.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p A _ x h
    apply tate_ext
    intro n
    show x.seq n = 0
    have h1 : p • x.seq (n + 1) = 0 := congrArg (fun t => t.seq (n + 1)) h
    rw [x.compat] at h1
    exact h1
  · intro G _ p A _ _ hb
    obtain ⟨m, hm⟩ := hb
    refine ⟨?_, ?_⟩
    · intro x hx
      apply tate_ext
      intro n
      show x.seq n = 0
      have fixed : ∀ k (g : G), g • x.seq k = x.seq k :=
        fun k g => congrArg (fun t => t.seq k) (hx g)
      have h0 := hm (x.seq (n + m)) (fixed _) ⟨n + m, x.torsion _⟩
      rw [iter] at h0
      exact h0
    · intro v hv n
      show (p ^ 0) • v.1.seq n = (p ^ v.2) • (0 : A)
      rw [pow_zero, one_smul, smul_zero]
      have h0 := hm ((p ^ v.2) • v.1.seq (n + (v.2 + m)))
        (fun g => by rw [smul_comm]; exact hv g _)
        ⟨n + (v.2 + m), by rw [smul_comm, v.1.torsion, smul_zero]⟩
      rw [← iter v.1 (v.2 + m) n, pow_add, mul_comm, mul_smul]
      exact h0
  · intro G _ p A _ _ hx'
    obtain ⟨x, hx0, hx⟩ := hx'
    refine ⟨(x, 0), ?_, ?_⟩
    · intro g n
      show (p ^ 0) • (g • x.seq n) = (p ^ 0) • x.seq n
      rw [show g • x.seq n = x.seq n from congrArg (fun t => t.seq n) (hx g)]
    · intro h
      apply hx0
      apply tate_ext
      intro n
      have h1 : (p ^ 0) • x.seq n = (p ^ 0) • (0 : A) := h n
      simpa [tateZero] using h1
  · intro k G V _ _ _ _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro g w hw
      have hw' : ∀ g : G, g • w = w := hw
      change ∀ h : G, h • (g • w) = g • w
      intro h
      rw [hw' g, hw' h]
    · intro W χ hχ hg
      obtain ⟨g, hg⟩ := hg
      rw [eq_bot_iff]
      rintro w ⟨hw1, hw2⟩
      have e1 := hχ g w hw1
      have e2 : g • w = w := hw2 g
      rw [e2] at e1
      have e3 : ((χ g : k) - 1) • w = 0 := by
        rw [sub_smul, one_smul, ← e1, sub_self]
      have e4 := charfix (G := G) (χ g) hg w e3
      rw [e4]; exact Submodule.zero_mem _
    · intro W₁ W₂ χ₁ χ₂ hsup hinf h1 h2 hg1 hg2
      obtain ⟨g1, hg1⟩ := hg1
      obtain ⟨g2, hg2⟩ := hg2
      rw [eq_bot_iff]
      intro v hv
      have hv' : ∀ g : G, g • v = v := hv
      have hmem : v ∈ W₁ ⊔ W₂ := by rw [hsup]; exact Submodule.mem_top
      obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.mp hmem
      have key : ∀ g : G, ((χ₁ g : k) - 1) • w1 = 0 ∧ ((χ₂ g : k) - 1) • w2 = 0 := by
        intro g
        have e := hv' g
        rw [smul_add, h1 g w1 hw1, h2 g w2 hw2] at e
        have ez : ((χ₁ g : k) - 1) • w1 = -(((χ₂ g : k) - 1) • w2) := by
          rw [sub_smul, sub_smul, one_smul, one_smul]
          have e' : (χ₁ g : k) • w1 = w1 + w2 - (χ₂ g : k) • w2 := eq_sub_of_add_eq e
          rw [e']; abel
        have hz1 : ((χ₁ g : k) - 1) • w1 ∈ W₁ := W₁.smul_mem _ hw1
        have hz2 : ((χ₁ g : k) - 1) • w1 ∈ W₂ := by
          rw [ez]; exact W₂.neg_mem (W₂.smul_mem _ hw2)
        have hz : ((χ₁ g : k) - 1) • w1 = 0 := by
          have hin : ((χ₁ g : k) - 1) • w1 ∈ W₁ ⊓ W₂ := ⟨hz1, hz2⟩
          rw [hinf] at hin
          exact (Submodule.mem_bot k).mp hin
        refine ⟨hz, ?_⟩
        rw [hz] at ez
        exact neg_eq_zero.mp ez.symm
      have z1 := charfix (G := G) (χ₁ g1) hg1 w1 (key g1).1
      have z2 := charfix (G := G) (χ₂ g2) hg2 w2 (key g2).2
      rw [z1, z2, add_zero]; exact Submodule.zero_mem _
  · refine ⟨ℚˣ, inferInstance, ℚ × ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
      Submodule.prod ⊤ ⊥, Submodule.prod ⊥ ⊤, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g w hw
      rw [Units.smul_def]; exact Submodule.smul_mem _ _ hw
    · intro g w hw
      rw [Units.smul_def]; exact Submodule.smul_mem _ _ hw
    · intro h
      have hm : ((1 : ℚ), (0 : ℚ)) ∈ Submodule.prod (⊤ : Submodule ℚ ℚ) (⊥ : Submodule ℚ ℚ) := by
        simp [Submodule.mem_prod]
      rw [h] at hm
      simp at hm
    · intro h
      have hm : ((0 : ℚ), (1 : ℚ)) ∈ Submodule.prod (⊤ : Submodule ℚ ℚ) (⊥ : Submodule ℚ ℚ) := by
        rw [h]; exact Submodule.mem_top
      simp [Submodule.mem_prod] at hm
    · intro h
      have hm : ((0 : ℚ), (1 : ℚ)) ∈ Submodule.prod (⊥ : Submodule ℚ ℚ) (⊤ : Submodule ℚ ℚ) := by
        simp [Submodule.mem_prod]
      rw [h] at hm
      simp at hm
    · intro h
      have hm : ((1 : ℚ), (0 : ℚ)) ∈ Submodule.prod (⊥ : Submodule ℚ ℚ) (⊤ : Submodule ℚ ℚ) := by
        rw [h]; exact Submodule.mem_top
      simp [Submodule.mem_prod] at hm
    · rw [Submodule.prod_sup_prod]; simp
    · rw [Submodule.prod_inf_prod]; simp
    · rw [eq_bot_iff]
      intro v hv
      have hv' : ∀ g : ℚˣ, g • v = v := hv
      have h2 := hv' (Units.mk0 (2 : ℚ) (by norm_num))
      rw [Units.smul_def, Units.val_mk0, two_smul] at h2
      have h3 : v + v = v + 0 := by rw [add_zero]; exact h2
      rw [add_left_cancel h3]; exact Submodule.zero_mem _
