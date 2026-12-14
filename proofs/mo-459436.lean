import OMAStatements.S_mo_459436
import Mathlib.Tactic

namespace OMA.P_mo_459436
open OMA.S_mo_459436

variable {R V1 V0 W1 W0 : Type*} [Ring R]
  [AddCommGroup V1] [Module R V1] [AddCommGroup V0] [Module R V0]
  [AddCommGroup W1] [Module R W1] [AddCommGroup W0] [Module R W0]

theorem ker1_iff (dX : V1 →ₗ[R] V0) (f1 : V1 →ₗ[R] W1) :
    LinearMap.ker (fiberMap1 dX f1) = ⊥ ↔ ∀ v, dX v = 0 → f1 v = 0 → v = 0 := by
  rw [LinearMap.ker_eq_bot']
  constructor
  · intro h v h1 h2
    exact h v (Prod.ext h1 h2)
  · intro h v hv
    have hv' : (dX v, f1 v) = (0, 0) := hv
    exact h v (Prod.ext_iff.mp hv').1 (Prod.ext_iff.mp hv').2

theorem inj_neg1_iff (dX : V1 →ₗ[R] V0) (dY : W1 →ₗ[R] W0) (f1 : V1 →ₗ[R] W1)
    (f0 : V0 →ₗ[R] W0) (hcomm : f0.comp dX = dY.comp f1) :
    Function.Injective (hNeg1Map dX dY f1 f0 hcomm) ↔ ∀ v, dX v = 0 → f1 v = 0 → v = 0 := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro h v h1 h2
    have := h ⟨v, h1⟩ (Subtype.ext h2)
    exact congrArg Subtype.val this
  · rintro h ⟨v, hv⟩ e
    apply Subtype.ext
    exact h v hv (congrArg Subtype.val e)

theorem surj_neg1_iff (dX : V1 →ₗ[R] V0) (dY : W1 →ₗ[R] W0) (f1 : V1 →ₗ[R] W1)
    (f0 : V0 →ₗ[R] W0) (hcomm : f0.comp dX = dY.comp f1) :
    Function.Surjective (hNeg1Map dX dY f1 f0 hcomm) ↔
      ∀ w, dY w = 0 → ∃ v, dX v = 0 ∧ f1 v = w := by
  constructor
  · intro h w hw
    obtain ⟨⟨v, hv⟩, e⟩ := h ⟨w, hw⟩
    exact ⟨v, hv, congrArg Subtype.val e⟩
  · rintro h ⟨w, hw⟩
    obtain ⟨v, h1, h2⟩ := h w hw
    exact ⟨⟨v, h1⟩, Subtype.ext h2⟩

theorem inj_zero_iff (dX : V1 →ₗ[R] V0) (dY : W1 →ₗ[R] W0) (f1 : V1 →ₗ[R] W1)
    (f0 : V0 →ₗ[R] W0) (hcomm : f0.comp dX = dY.comp f1) :
    Function.Injective (hZeroMap dX dY f1 f0 hcomm) ↔
      ∀ u, (∃ w, dY w = f0 u) → ∃ v, dX v = u := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · rintro h u ⟨w, hw⟩
    have h0 : hZeroMap dX dY f1 f0 hcomm (Submodule.Quotient.mk u) = 0 := by
      show Submodule.Quotient.mk (f0 u) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨w, hw⟩
    have := h _ h0
    rw [Submodule.Quotient.mk_eq_zero] at this
    exact this
  · intro h q
    induction q using Submodule.Quotient.induction_on with
    | _ u =>
      intro e
      change Submodule.Quotient.mk (f0 u) = 0 at e
      rw [Submodule.Quotient.mk_eq_zero] at e ⊢
      exact h u e

theorem surj_zero_iff (dX : V1 →ₗ[R] V0) (dY : W1 →ₗ[R] W0) (f1 : V1 →ₗ[R] W1)
    (f0 : V0 →ₗ[R] W0) (hcomm : f0.comp dX = dY.comp f1) :
    Function.Surjective (hZeroMap dX dY f1 f0 hcomm) ↔
      ∀ w0, ∃ u w, f0 u - dY w = w0 := by
  constructor
  · intro h w0
    obtain ⟨q, hq⟩ := h (Submodule.Quotient.mk w0)
    induction q using Submodule.Quotient.induction_on with
    | _ u =>
      change Submodule.Quotient.mk (f0 u) = Submodule.Quotient.mk w0 at hq
      rw [Submodule.Quotient.eq] at hq
      obtain ⟨w, hw⟩ := hq
      exact ⟨u, w, by rw [hw]; abel⟩
  · intro h q
    induction q using Submodule.Quotient.induction_on with
    | _ w0 =>
      obtain ⟨u, w, e⟩ := h w0
      refine ⟨Submodule.Quotient.mk u, ?_⟩
      change Submodule.Quotient.mk (f0 u) = Submodule.Quotient.mk w0
      rw [Submodule.Quotient.eq]
      exact ⟨w, by rw [← e]; abel⟩

theorem exact_iff (dX : V1 →ₗ[R] V0) (dY : W1 →ₗ[R] W0) (f1 : V1 →ₗ[R] W1)
    (f0 : V0 →ₗ[R] W0) (hcomm : f0.comp dX = dY.comp f1) :
    LinearMap.ker (fiberMap0 dY f0) = LinearMap.range (fiberMap1 dX f1) ↔
      ∀ u w, f0 u = dY w → ∃ v, dX v = u ∧ f1 v = w := by
  constructor
  · intro h u w e
    have hm : ((u, w) : V0 × W1) ∈ LinearMap.ker (fiberMap0 dY f0) := by
      show f0 u - dY w = 0
      rw [e, sub_self]
    rw [h] at hm
    obtain ⟨v, hv⟩ := hm
    have hv' : (dX v, f1 v) = (u, w) := hv
    exact ⟨v, (Prod.ext_iff.mp hv').1, (Prod.ext_iff.mp hv').2⟩
  · intro h
    apply le_antisymm
    · rintro ⟨u, w⟩ hp
      have e : f0 u - dY w = 0 := hp
      obtain ⟨v, h1, h2⟩ := h u w (sub_eq_zero.mp e)
      exact ⟨v, Prod.ext h1 h2⟩
    · rintro _ ⟨v, rfl⟩
      show f0 (dX v) - dY (f1 v) = 0
      have := LinearMap.congr_fun hcomm v
      have e : f0 (dX v) = dY (f1 v) := this
      rw [e, sub_self]

theorem range0_iff (dY : W1 →ₗ[R] W0) (f0 : V0 →ₗ[R] W0) :
    LinearMap.range (fiberMap0 dY f0) = ⊤ ↔ ∀ w0, ∃ u w, f0 u - dY w = w0 := by
  rw [LinearMap.range_eq_top]
  constructor
  · intro h w0
    obtain ⟨⟨u, w⟩, e⟩ := h w0
    exact ⟨u, w, e⟩
  · intro h w0
    obtain ⟨u, w, e⟩ := h w0
    exact ⟨(u, w), e⟩

theorem core (dX : V1 →ₗ[R] V0) (dY : W1 →ₗ[R] W0) (f1 : V1 →ₗ[R] W1)
    (f0 : V0 →ₗ[R] W0) (hcomm : f0.comp dX = dY.comp f1) :
    (∀ u w, f0 u = dY w → ∃ v, dX v = u ∧ f1 v = w) ↔
      (∀ w, dY w = 0 → ∃ v, dX v = 0 ∧ f1 v = w) ∧
        (∀ u, (∃ w, dY w = f0 u) → ∃ v, dX v = u) := by
  constructor
  · intro h
    refine ⟨fun w hw => h 0 w (by rw [map_zero, hw]), ?_⟩
    rintro u ⟨w, hw⟩
    obtain ⟨v, h1, -⟩ := h u w hw.symm
    exact ⟨v, h1⟩
  · rintro ⟨hs, hi⟩ u w e
    obtain ⟨v, hv⟩ := hi u ⟨w, e.symm⟩
    have hc : f0 (dX v) = dY (f1 v) := LinearMap.congr_fun hcomm v
    have h0 : dY (w - f1 v) = 0 := by
      rw [map_sub, ← e, ← hv, hc, sub_self]
    obtain ⟨v', h1, h2⟩ := hs (w - f1 v) h0
    refine ⟨v + v', ?_, ?_⟩
    · rw [map_add, h1, add_zero, hv]
    · rw [map_add, h2]; abel

end OMA.P_mo_459436

open OMA.S_mo_459436 OMA.P_mo_459436 in
/-- Translate each kernel/range/injectivity/surjectivity condition into an elementwise statement and chase the diagram; the three examples use zero maps between PUnit and R. -/
theorem OMA.solution : type_of% @OMA.S_mo_459436.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R V1 V0 W1 W0 _ _ _ _ _ _ _ _ _ dX dY f1 f0 hcomm
    have hc := core dX dY f1 f0 hcomm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext v
      show f0 (dX v) - dY (f1 v) = 0
      have e : f0 (dX v) = dY (f1 v) := LinearMap.congr_fun hcomm v
      rw [e, sub_self]
    · rw [ker1_iff, inj_neg1_iff]
    · rw [exact_iff dX dY f1 f0 hcomm, surj_neg1_iff, inj_zero_iff]
      exact hc
    · unfold Function.Bijective
      rw [ker1_iff, exact_iff dX dY f1 f0 hcomm, surj_neg1_iff, inj_zero_iff, inj_neg1_iff]
      rw [hc]
      tauto
    · unfold Function.Bijective
      rw [ker1_iff, exact_iff dX dY f1 f0 hcomm, surj_neg1_iff, inj_zero_iff, inj_neg1_iff,
        range0_iff, surj_zero_iff]
      rw [hc]
      tauto
  · intro R _ _
    dsimp only
    rw [inj_neg1_iff, inj_zero_iff, surj_neg1_iff, Ne,
      exact_iff (0 : PUnit →ₗ[R] PUnit) (0 : R →ₗ[R] PUnit) (0 : PUnit →ₗ[R] R)
        (0 : PUnit →ₗ[R] PUnit) rfl]
    refine ⟨fun v _ _ => Subsingleton.elim _ _, fun u _ => ⟨0, Subsingleton.elim _ _⟩, ?_, ?_⟩
    · intro h
      obtain ⟨v, -, hv⟩ := h 1 (Subsingleton.elim _ _)
      simp at hv
    · intro h
      obtain ⟨v, -, hv⟩ := h 0 1 (Subsingleton.elim _ _)
      simp at hv
  · intro R _ _
    dsimp only
    rw [inj_neg1_iff, inj_zero_iff, surj_neg1_iff, Ne, ker1_iff]
    refine ⟨fun w _ => ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun u _ => ⟨0, Subsingleton.elim _ _⟩, ?_, ?_⟩
    · intro h
      exact one_ne_zero (h 1 (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    · intro h
      exact one_ne_zero (h 1 (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  · intro R _ _
    dsimp only
    unfold Function.Bijective
    rw [inj_neg1_iff, inj_zero_iff, surj_neg1_iff, Ne,
      exact_iff (0 : PUnit →ₗ[R] R) (0 : PUnit →ₗ[R] PUnit) (0 : PUnit →ₗ[R] PUnit)
        (0 : R →ₗ[R] PUnit) rfl]
    refine ⟨⟨fun v _ _ => Subsingleton.elim _ _,
      fun w _ => ⟨0, rfl, Subsingleton.elim _ _⟩⟩, ?_, ?_⟩
    · intro h
      obtain ⟨v, hv⟩ := h 1 ⟨0, Subsingleton.elim _ _⟩
      simp at hv
    · intro h
      obtain ⟨v, hv, -⟩ := h 1 0 (Subsingleton.elim _ _)
      simp at hv
