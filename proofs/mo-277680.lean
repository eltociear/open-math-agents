import OMAStatements.S_mo_277680
import Mathlib

namespace OMA.P_mo_277680
open OMA.S_mo_277680

theorem part1 (K : TTCategory) (X : Type) (σ : SupportDatum K X) (x : X) :
    IsPrimeIdeal K (balmerPrime K σ x) ∧
      (∀ a, balmerClosed K a (balmerPrime K σ x) ↔ σ.supp a x = true) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> unfold balmerPrime
  · exact σ.supp_zero x
  · intro a b h hb
    cases ha : σ.supp a x
    · rfl
    · have := σ.supp_retract x h ha; rw [hb] at this; exact absurd this (by simp)
  · intro a ha; rw [σ.supp_shift]; exact ha
  · intro a ha; rw [σ.supp_unshift]; exact ha
  · intro a b ha hb; rw [σ.supp_oplus, ha, hb]; rfl
  · intro a b c h ha hc
    cases hb : σ.supp b x
    · rfl
    · rcases σ.supp_tri x h hb with h' | h'
      · rw [ha] at h'; exact absurd h' (by simp)
      · rw [hc] at h'; exact absurd h' (by simp)
  · intro a b ha; rw [σ.supp_tensor, ha]; rfl
  · intro a b hb; rw [σ.supp_tensor, hb]; simp
  · rw [σ.supp_unit]; simp
  · intro a b h
    rw [σ.supp_tensor] at h
    cases ha : σ.supp a x
    · exact Or.inl rfl
    · rw [ha] at h; exact Or.inr (by simpa using h)
  · intro a; simp [balmerClosed]

def prodList (K : TTCategory) {X : Type} (c : X → K.Obj) : List X → K.Obj
  | [] => K.unit
  | x :: rest => K.tensor (c x) (prodList K c rest)

theorem prodList_supp (K : TTCategory) {X : Type} (σ : SupportDatum K X) (c : X → K.Obj) :
    ∀ (l : List X) (y : X), y ∈ l → σ.supp (c y) y = false → σ.supp (prodList K c l) y = false
  | [], y, h, _ => by simp at h
  | x :: rest, y, h, hy => by
    simp only [prodList, σ.supp_tensor]
    rcases List.mem_cons.mp h with h | h
    · subst h; rw [hy]; rfl
    · rw [prodList_supp K σ c rest y h hy]; simp

theorem prodList_prime (K : TTCategory) {X : Type} (c : X → K.Obj) (P : K.Obj → Prop)
    (hP : IsPrimeIdeal K P) : ∀ l : List X, P (prodList K c l) → ∃ x ∈ l, P (c x)
  | [], h => absurd h hP.proper
  | x :: rest, h => by
    rcases hP.prime h with h | h
    · exact ⟨x, List.mem_cons_self .., h⟩
    · obtain ⟨y, hy, hy'⟩ := prodList_prime K c P hP rest h
      exact ⟨y, List.mem_cons_of_mem _ hy, hy'⟩

theorem part3 (K : TTCategory) (X : Type) (σ : SupportDatum K X) (pts : List X)
      (hpts : ∀ x : X, x ∈ pts)
      (hcl : ∀ {a b : K.Obj}, (∀ x, σ.supp a x = true → σ.supp b x = true) →
        ∀ I, IsThickTensorIdeal K I → I b → I a)
      (hc : ∀ x : X, ∃ c : K.Obj, ∀ y : X, σ.supp c y = false ↔ y = x)
      (P : K.Obj → Prop) (hP : IsPrimeIdeal K P) :
        ∃ x : X, (∀ a, P a ↔ balmerPrime K σ x a) ∧
          (∀ y : X, (∀ a, P a ↔ balmerPrime K σ y a) → y = x) := by
  choose c hc using hc
  have hprod : P (prodList K c pts) := by
    apply hcl _ P hP.ideal hP.ideal.zero_mem
    intro y hy
    rw [prodList_supp K σ c pts y (hpts y) ((hc y y).mpr rfl)] at hy
    exact absurd hy (by simp)
  obtain ⟨x, -, hx⟩ := prodList_prime K c P hP pts hprod
  have key : ∀ a, P a ↔ balmerPrime K σ x a := by
    intro a
    unfold balmerPrime
    constructor
    · intro ha
      by_contra hs
      simp only [Bool.not_eq_false] at hs
      apply hP.proper
      apply hcl _ P hP.ideal (hP.ideal.oplus_closed ha hx)
      intro y _
      rw [σ.supp_oplus]
      by_cases hy : y = x
      · subst hy; rw [hs]; rfl
      · have : σ.supp (c x) y = true := by
          cases h : σ.supp (c x) y
          · exact absurd ((hc x y).mp h) hy
          · rfl
        rw [this]; simp
    · intro ha
      apply hcl _ P hP.ideal hx
      intro y hy
      cases h : σ.supp (c x) y
      · have := (hc x y).mp h; subst this; rw [ha] at hy; exact absurd hy (by simp)
      · rfl
  refine ⟨x, key, fun y hy => ?_⟩
  by_contra hne
  have h1 : σ.supp (c x) x = false := (hc x x).mpr rfl
  have h2 : σ.supp (c x) y = false := (hy (c x)).mp ((key (c x)).mpr h1)
  exact hne ((hc x y).mp h2)

def tri3 (x y z : Bool) : Bool := (!y || x || z) && (!x || y || z) && (!z || x || y)

abbrev K0 : TTCategory where
  Obj := Bool
  zero := false
  unit := true
  oplus a b := a || b
  shift a := a
  unshift a := a
  tensor a b := a && b
  isTri a b c := tri3 a b c = true
  isRetract a b := (!a || b) = true
  tri_rotate := by decide
  tri_rotate_inv := by decide
  retract_refl := by decide
  retract_oplus_left := by decide
  retract_oplus_right := by decide
  tensor_comm_retract := by decide
  tensor_unit_retract := by decide

theorem part4 : ∃ K : TTCategory,
      ∃ P₀ : K.Obj → Prop, IsPrimeIdeal K P₀ ∧
        ∀ P : K.Obj → Prop, IsPrimeIdeal K P → ∀ a, P a ↔ P₀ a := by
  refine ⟨K0, fun a => a = false, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  all_goals (try decide)
  intro P hP a
  have h0 : P false := hP.ideal.zero_mem
  have h1 : ¬ P true := hP.proper
  cases a <;> simp [h0, h1]

abbrev K1 : TTCategory where
  Obj := Bool × Bool
  zero := (false, false)
  unit := (true, true)
  oplus a b := (a.1 || b.1, a.2 || b.2)
  shift a := a
  unshift a := a
  tensor a b := (a.1 && b.1, a.2 && b.2)
  isTri a b c := (tri3 a.1 b.1 c.1 && tri3 a.2 b.2 c.2) = true
  isRetract a b := ((!a.1 || b.1) && (!a.2 || b.2)) = true
  tri_rotate := by decide
  tri_rotate_inv := by decide
  retract_refl := by decide
  retract_oplus_left := by decide
  retract_oplus_right := by decide
  tensor_comm_retract := by decide
  tensor_unit_retract := by decide

abbrev K2 : TTCategory where
  Obj := Fin 3
  zero := 0
  unit := 2
  oplus a b := max a b
  shift a := a
  unshift a := a
  tensor a b := min a b
  isTri a b c := b ≤ max a c ∧ a ≤ max b c ∧ c ≤ max a b
  isRetract a b := a ≤ b
  tri_rotate := by decide
  tri_rotate_inv := by decide
  retract_refl := by decide
  retract_oplus_left := by decide
  retract_oplus_right := by decide
  tensor_comm_retract := by decide
  tensor_unit_retract := by decide

theorem part5 : ∃ (K_Dmod K_Perf : TTCategory),
      (∃ P_U P_Z : K_Dmod.Obj → Prop,
        IsPrimeIdeal K_Dmod P_U ∧ IsPrimeIdeal K_Dmod P_Z ∧
        ¬ (∀ a, P_U a → P_Z a) ∧ ¬ (∀ a, P_Z a → P_U a) ∧
        ∀ P : K_Dmod.Obj → Prop, IsPrimeIdeal K_Dmod P →
          (∀ a, P a ↔ P_U a) ∨ (∀ a, P a ↔ P_Z a)) ∧
      (∃ Q_U Q_Z : K_Perf.Obj → Prop,
        IsPrimeIdeal K_Perf Q_U ∧ IsPrimeIdeal K_Perf Q_Z ∧
        (∀ a, Q_U a → Q_Z a) ∧ (∃ a, Q_Z a ∧ ¬ Q_U a)) := by
  refine ⟨K1, K2, ⟨fun a => a.1 = false, fun a => a.2 = false,
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩,
    ?_, ?_, ?_⟩, ⟨fun a : Fin 3 => a = 0, fun a : Fin 3 => a ≤ 1,
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩,
    ?_, ?_⟩⟩
  all_goals (try decide)
  intro P hP
  have h0 : P (false, false) := hP.ideal.zero_mem
  have h1 : ¬ P (true, true) := hP.proper
  have hret : ∀ a b : Bool × Bool, ((!a.1 || b.1) && (!a.2 || b.2)) = true → P b → P a :=
    fun a b h hb => hP.ideal.retract_closed (K := K1) h hb
  have hor : ∀ a b : Bool × Bool, P a → P b → P (a.1 || b.1, a.2 || b.2) :=
    fun a b ha hb => hP.ideal.oplus_closed (K := K1) ha hb
  have hpr : P (true, false) ∨ P (false, true) := hP.prime (K := K1) (a := (true, false))
    (b := (false, true)) h0
  rcases hpr with h | h
  · right
    intro a
    rcases a with ⟨_ | _, _ | _⟩
    · simp [h0]
    · simp only [Bool.true_eq_false, iff_false]; intro ha; exact h1 (by simpa using hor _ _ h ha)
    · simp only [iff_true]; exact h
    · simp [h1]
  · left
    intro a
    rcases a with ⟨_ | _, _ | _⟩
    · simp [h0]
    · simp only [iff_true]; exact h
    · simp only [Bool.true_eq_false, iff_false]; intro ha; exact h1 (by simpa using hor _ _ h ha)
    · simp [h1]

end OMA.P_mo_277680

open OMA.P_mo_277680 OMA.S_mo_277680 in
/-- Point primes come from the support axioms; classification via the tensor product of the
point-complement objects; explicit Bool, Bool×Bool and Fin 3 lattice models for the examples. -/
theorem OMA.solution : type_of% @OMA.S_mo_277680.main := by
  refine ⟨part1, ?_, part3, part4, part5⟩
  intro K X σ hsep x y hxy h
  obtain ⟨a, ha1, ha2⟩ := hsep y x (Ne.symm hxy)
  have := h a ha2
  unfold balmerPrime at this
  rw [ha1] at this; exact absurd this (by simp)
