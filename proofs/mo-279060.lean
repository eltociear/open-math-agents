import OMAStatements.S_mo_279060

namespace OMA.P_mo_279060
open OMA.S_mo_279060

theorem comp_consEnv {D D' : Type} (e : D → D') (z : D) (env : Nat → D) :
    (fun n => e (consEnv z env n)) = consEnv (e z) (fun n => e (env n)) := by
  funext n; cases n <;> rfl

theorem delta0_abs {M N : SetModel} (E : EndExtension M N) (φ : Delta0Formula) :
    ∀ env : Nat → M.Dom, evalDelta0 M env φ ↔ evalDelta0 N (fun n => E.emb (env n)) φ := by
  induction φ with
  | eq i j => intro env; exact ⟨fun h => congrArg E.emb h, fun h => E.inj _ _ h⟩
  | mem i j => intro env; exact E.pres_mem _ _
  | not φ ih => intro env; simp only [evalDelta0]; rw [ih env]
  | and φ ψ ih1 ih2 => intro env; simp only [evalDelta0]; rw [ih1 env, ih2 env]
  | or φ ψ ih1 ih2 => intro env; simp only [evalDelta0]; rw [ih1 env, ih2 env]
  | bExists b φ ih =>
    intro env
    simp only [evalDelta0]
    constructor
    · rintro ⟨z, hz, h⟩
      refine ⟨E.emb z, (E.pres_mem _ _).mp hz, ?_⟩
      rw [← comp_consEnv]; exact (ih _).mp h
    · rintro ⟨z, hz, h⟩
      obtain ⟨z0, rfl, hz0⟩ := E.end_ext _ _ hz
      refine ⟨z0, hz0, ?_⟩
      rw [← comp_consEnv] at h; exact (ih _).mpr h
  | bForall b φ ih =>
    intro env
    simp only [evalDelta0]
    constructor
    · intro h z hz
      obtain ⟨z0, rfl, hz0⟩ := E.end_ext _ _ hz
      rw [← comp_consEnv]; exact (ih _).mp (h z0 hz0)
    · intro h z hz
      have := h (E.emb z) ((E.pres_mem _ _).mp hz)
      rw [← comp_consEnv] at this; exact (ih _).mpr this

theorem sigma1_up {M N : SetModel} (E : EndExtension M N) (φ : Sigma1Formula) :
    ∀ env : Nat → M.Dom, evalSigma1 M env φ → evalSigma1 N (fun n => E.emb (env n)) φ := by
  induction φ with
  | ofDelta0 φ => intro env h; exact (delta0_abs E φ env).mp h
  | and φ ψ ih1 ih2 => intro env h; exact ⟨ih1 _ h.1, ih2 _ h.2⟩
  | or φ ψ ih1 ih2 => intro env h; exact h.elim (fun h => Or.inl (ih1 _ h)) (fun h => Or.inr (ih2 _ h))
  | bExists b φ ih =>
    intro env h
    obtain ⟨z, hz, h⟩ := h
    refine ⟨E.emb z, (E.pres_mem _ _).mp hz, ?_⟩
    rw [← comp_consEnv]; exact ih _ h
  | bForall b φ ih =>
    intro env h z hz
    obtain ⟨z0, rfl, hz0⟩ := E.end_ext _ _ hz
    rw [← comp_consEnv]; exact ih _ (h z0 hz0)
  | uExists φ ih =>
    intro env h
    obtain ⟨z, h⟩ := h
    refine ⟨E.emb z, ?_⟩
    rw [← comp_consEnv]; exact ih _ h

theorem upRen_cons {D : Type} (σ : Nat → Nat) (z : D) (env : Nat → D) :
    (fun n => consEnv z env (upRen σ n)) = consEnv z (fun n => env (σ n)) := by
  funext n; cases n <;> rfl

theorem subst_delta0 (M : SetModel) (φ : Delta0Formula) :
    ∀ (σ : Nat → Nat) (env : Nat → M.Dom),
      evalDelta0 M env (substDelta0 σ φ) ↔ evalDelta0 M (fun n => env (σ n)) φ := by
  induction φ with
  | eq i j => intro σ env; exact Iff.rfl
  | mem i j => intro σ env; exact Iff.rfl
  | not φ ih => intro σ env; simp only [evalDelta0, substDelta0]; rw [ih]
  | and φ ψ ih1 ih2 => intro σ env; simp only [evalDelta0, substDelta0]; rw [ih1, ih2]
  | or φ ψ ih1 ih2 => intro σ env; simp only [evalDelta0, substDelta0]; rw [ih1, ih2]
  | bExists b φ ih =>
    intro σ env; simp only [evalDelta0, substDelta0]
    exact exists_congr fun z => and_congr Iff.rfl (by rw [ih, upRen_cons])
  | bForall b φ ih =>
    intro σ env; simp only [evalDelta0, substDelta0]
    exact forall_congr' fun z => imp_congr Iff.rfl (by rw [ih, upRen_cons])

theorem subst_sigma1 (M : SetModel) (φ : Sigma1Formula) :
    ∀ (σ : Nat → Nat) (env : Nat → M.Dom),
      evalSigma1 M env (substSigma1 σ φ) ↔ evalSigma1 M (fun n => env (σ n)) φ := by
  induction φ with
  | ofDelta0 φ => intro σ env; exact subst_delta0 M φ σ env
  | and φ ψ ih1 ih2 => intro σ env; simp only [evalSigma1, substSigma1]; rw [ih1, ih2]
  | or φ ψ ih1 ih2 => intro σ env; simp only [evalSigma1, substSigma1]; rw [ih1, ih2]
  | bExists b φ ih =>
    intro σ env; simp only [evalSigma1, substSigma1]
    exact exists_congr fun z => and_congr Iff.rfl (by rw [ih, upRen_cons])
  | bForall b φ ih =>
    intro σ env; simp only [evalSigma1, substSigma1]
    exact forall_congr' fun z => imp_congr Iff.rfl (by rw [ih, upRen_cons])
  | uExists φ ih =>
    intro σ env; simp only [evalSigma1, substSigma1]
    exact exists_congr fun z => by rw [ih, upRen_cons]

theorem graph_comp (M : SetModel) (φ ψ : Sigma1Formula) (x y : M.Dom) :
    Graph M (compSigma1 φ ψ) x y ↔ ∃ z : M.Dom, Graph M φ x z ∧ Graph M ψ z y := by
  simp only [Graph, compSigma1, evalSigma1]
  refine exists_congr fun z => ?_
  rw [subst_sigma1, subst_sigma1]
  have e1 : (fun n => consEnv z (env2 x y) (if n = 0 then 1 else 0)) = env2 x z := by
    funext n; cases n <;> rfl
  have e2 : (fun n => consEnv z (env2 x y) (if n = 0 then 0 else 2)) = env2 z y := by
    funext n; cases n <;> rfl
  rw [e1, e2]

end OMA.P_mo_279060

open OMA.S_mo_279060 in
/-- Δ₀ formulas are absolute and Σ₁ formulas persist upward along end-extensions, so functionality in N pins the value; composition is the given syntactic composition, via a renaming lemma. -/
theorem OMA.solution : type_of% @OMA.S_mo_279060.main := by
  refine ⟨fun M N E φ hF x y hxy z => ?_, fun φ ψ => ⟨compSigma1 φ ψ, fun M => ⟨?_, ?_⟩⟩⟩
  · have hup : Graph N φ (E.emb x) (E.emb y) := by
      have := OMA.P_mo_279060.sigma1_up E φ (env2 x y) hxy
      have e : (fun n => E.emb (env2 x y n)) = env2 (E.emb x) (E.emb y) := by
        funext n; cases n <;> rfl
      rw [e] at this; exact this
    exact ⟨fun h => hF _ _ _ h hup, fun h => h ▸ hup⟩
  · exact OMA.P_mo_279060.graph_comp M φ ψ
  · intro hφ hψ x y1 y2 h1 h2
    obtain ⟨z1, a1, b1⟩ := (OMA.P_mo_279060.graph_comp M φ ψ x y1).mp h1
    obtain ⟨z2, a2, b2⟩ := (OMA.P_mo_279060.graph_comp M φ ψ x y2).mp h2
    have := hφ _ _ _ a1 a2
    subst this
    exact hψ _ _ _ b1 b2
