import OMAStatements.S_mo_511397
import Mathlib

namespace OMA.P_mo_511397

open OMA.S_mo_511397

def kfun {F G W : Type} [Field F] [Group G] [AddCommGroup W] [Module F W]
    (K : Subgroup G) [DecidablePred (· ∈ K)] (σ : GroupRep F K W) (w : W) : CInd K σ where
  toFun := fun g => if h : g ∈ K then σ.act ⟨g, h⟩ w else 0
  equivariant := by
    intro k g
    by_cases hg : g ∈ K
    · have hkg : (k : G) * g ∈ K := K.mul_mem k.2 hg
      rw [dif_pos hkg, dif_pos hg, ← σ.act_mul]
      rfl
    · have hkg : (k : G) * g ∉ K := fun h => hg (by
        have := K.mul_mem (K.inv_mem k.2) h
        rwa [← mul_assoc, inv_mul_cancel, one_mul] at this)
      rw [dif_neg hkg, dif_neg hg, map_zero]
  finSuppModK := by
    refine ⟨[1], fun g hg => ⟨1, List.mem_singleton_self _, ?_⟩⟩
    by_contra h
    rw [inv_one, mul_one] at h
    exact hg (dif_neg h)

theorem comb {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (K : Subgroup G) (π : GroupRep F G V) (v : V) (ℓ : V →ₗ[F] F)
    (hs : ∀ g : G, g ∉ K → matrixCoeff π v ℓ g = 0) (g : G) :
    ∀ (vComb lComb : List (F × G)),
      (∀ p ∈ lComb, ∀ q ∈ vComb, p.2 * g * q.2 ∉ K) →
      matrixCoeff π (linCombVec π v vComb) (linCombDual π ℓ lComb) g = 0 := by
  intro vComb lComb
  induction lComb with
  | nil => intro _; simp [matrixCoeff, linCombDual]
  | cons p rest ih =>
    intro h
    obtain ⟨d, hh⟩ := p
    have ih' := ih (fun p hp q hq => h p (List.mem_cons_of_mem _ hp) q hq)
    simp only [matrixCoeff, linCombDual] at ih' ⊢
    rw [LinearMap.add_apply, ih', add_zero, LinearMap.smul_apply, LinearMap.comp_apply]
    suffices hz : ℓ (π.act hh (π.act g (linCombVec π v vComb))) = 0 by rw [hz, smul_zero]
    have hq : ∀ q ∈ vComb, hh * g * q.2 ∉ K := fun q hq => h (d, hh) List.mem_cons_self q hq
    clear h ih ih'
    induction vComb with
    | nil => simp [linCombVec]
    | cons q rest ih =>
      obtain ⟨c, g'⟩ := q
      simp only [linCombVec, map_add, map_smul]
      rw [ih (fun q hq' => hq q (List.mem_cons_of_mem _ hq')), add_zero]
      have := hs (hh * g * g') (hq (c, g') List.mem_cons_self)
      simp only [matrixCoeff, π.act_mul] at this
      rw [this, smul_zero]

end OMA.P_mo_511397

/-- Support-on-K function f(k)=σ(k)w with evaluation at 1; finite coset support from f; translates and linear combinations by list induction; stabilizer and orbit map directly. -/
theorem OMA.solution : type_of% @OMA.S_mo_511397.main := by
  open OMA.S_mo_511397 OMA.P_mo_511397 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F G W _ _ _ _ K _ σ w lam
    refine ⟨kfun K σ w, fun φ => lam (φ.toFun 1), ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro f1 f2 f3 h; simp only [h, map_add]
    · intro c f1 f2 h; simp only [h, map_smul, smul_eq_mul]
    · intro g hg
      simp only [cIndAct, kfun, one_mul, dif_neg hg, map_zero]
    · intro k
      simp only [cIndAct, kfun, one_mul, dif_pos k.2]
    · intro h
      simp only [cIndAct, kfun, one_mul, dif_pos K.one_mem]
      convert h using 2
      exact σ.act_one w
    · intro k1 k2 g hg
      have : (k1 : G) * g * k2 ∉ K := by
        intro hm
        apply hg
        have := K.mul_mem (K.mul_mem (K.inv_mem k1.2) hm) (K.inv_mem k2.2)
        simpa [mul_assoc] using this
      simp only [cIndAct, kfun, one_mul, dif_neg this, map_zero]
  · intro F G W _ _ _ _ K σ f t lam
    obtain ⟨S, hS⟩ := f.finSuppModK
    refine ⟨S, fun g hg => ?_⟩
    have : f.toFun (t * g) ≠ 0 := by
      intro h0; apply hg; simp only [cIndAct, h0, map_zero]
    exact hS (t * g) this
  · intro F G V _ _ _ _ K π v ℓ hs
    refine ⟨?_, fun vComb lComb g => comb K π v ℓ hs g vComb lComb⟩
    intro g1 g2 g hg
    have := hs _ hg
    simp only [matrixCoeff, LinearMap.comp_apply, π.act_mul] at this ⊢
    exact this
  · intro F G V _ _ _ _ K π v ℓ hs hv
    refine ⟨?_, fun u x => ℓ (π.act x u), ?_, ?_, ?_⟩
    · intro g hg he
      have := hs g hg
      simp only [matrixCoeff, he] at this
      exact hv this
    · intro g x u; simp only [π.act_mul]
    · intro x hx; exact hs x hx
    · simpa [π.act_one] using hv
