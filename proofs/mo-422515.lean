import OMAStatements.S_mo_422515
import Mathlib.Tactic.Set
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Basic

namespace OMA.P_mo_422515
open OMA.S_mo_422515

lemma peano_standard : Peano standard := by
  refine ⟨fun a b h => Nat.succ.inj h, fun x h => Nat.succ_ne_zero x h, fun x => rfl,
    fun x y => rfl, fun x => rfl, fun x y => rfl, ?_⟩
  intro P h0 hs x
  induction x with
  | zero => exact h0
  | succ n ih => exact hs n ih

lemma numeral_standard (n : ℕ) : numeral standard n = n := by
  induction n with
  | zero => rfl
  | succ n ih => show Nat.succ (numeral standard n) = n + 1; rw [ih]

variable {D : Type} (M : Arithmetic D)

lemma numeral_inj (hM : Peano M) : Function.Injective (numeral M) := by
  obtain ⟨hinj, hne, -⟩ := hM
  intro a
  induction a with
  | zero =>
    intro b h
    cases b with
    | zero => rfl
    | succ b => exact absurd h.symm (hne _)
  | succ a ih =>
    intro b h
    cases b with
    | zero => exact absurd h (hne _)
    | succ b => exact congrArg Nat.succ (ih (hinj h))

lemma numeral_surj (hM : Peano M) : Function.Surjective (numeral M) := by
  obtain ⟨-, -, -, -, -, -, hind⟩ := hM
  intro x
  refine hind (fun x => ∃ n, numeral M n = x) ⟨0, rfl⟩ ?_ x
  rintro y ⟨n, rfl⟩
  exact ⟨n + 1, rfl⟩

lemma numeral_add (hM : Peano M) (a b : ℕ) :
    M.add (numeral M a) (numeral M b) = numeral M (a + b) := by
  obtain ⟨-, -, h0, hs, -⟩ := hM
  induction b with
  | zero => exact h0 _
  | succ b ih =>
    show M.add (numeral M a) (M.succ (numeral M b)) = M.succ (numeral M (a + b))
    rw [hs, ih]

lemma numeral_mul (hM : Peano M) (a b : ℕ) :
    M.mul (numeral M a) (numeral M b) = numeral M (a * b) := by
  have hadd := numeral_add M hM
  obtain ⟨-, -, -, -, h0, hs, -⟩ := hM
  induction b with
  | zero => exact h0 _
  | succ b ih =>
    show M.mul (numeral M a) (M.succ (numeral M b)) = numeral M (a * (b + 1))
    rw [hs, ih, hadd, Nat.mul_succ]

lemma transfer (hM : Peano M) (p : Formula) :
    ∀ (x : ℕ → ℕ) (X : ℕ → ℕ → Prop),
      holds M p ((Equiv.ofBijective _ ⟨numeral_inj M hM, numeral_surj M hM⟩) ∘ x)
        (fun i d => X i ((Equiv.ofBijective _ ⟨numeral_inj M hM, numeral_surj M hM⟩).symm d)) ↔
      holds standard p x X := by
  set E := Equiv.ofBijective _ ⟨numeral_inj M hM, numeral_surj M hM⟩ with hE
  have hEn : ∀ n, E n = numeral M n := fun n => rfl
  induction p with
  | falsum => intro x X; exact Iff.rfl
  | eq i j =>
    intro x X
    exact E.injective.eq_iff
  | zero i =>
    intro x X
    show E (x i) = M.zero ↔ x i = 0
    rw [show M.zero = E 0 from rfl]
    exact E.injective.eq_iff
  | succ i j =>
    intro x X
    show M.succ (E (x i)) = E (x j) ↔ Nat.succ (x i) = x j
    rw [show M.succ (E (x i)) = E (x i + 1) from rfl]
    exact E.injective.eq_iff
  | add i j k =>
    intro x X
    show M.add (E (x i)) (E (x j)) = E (x k) ↔ x i + x j = x k
    rw [hEn, hEn, numeral_add M hM, ← hEn]
    exact E.injective.eq_iff
  | mul i j k =>
    intro x X
    show M.mul (E (x i)) (E (x j)) = E (x k) ↔ x i * x j = x k
    rw [hEn, hEn, numeral_mul M hM, ← hEn]
    exact E.injective.eq_iff
  | mem i j =>
    intro x X
    show X j (E.symm (E (x i))) ↔ X j (x i)
    rw [E.symm_apply_apply]
  | imp p q ihp ihq =>
    intro x X
    exact imp_congr (ihp x X) (ihq x X)
  | allNum i p ih =>
    intro x X
    show (∀ a : D, holds M p (Function.update (E ∘ x) i a) _) ↔
      ∀ a : ℕ, holds standard p (Function.update x i a) X
    constructor
    · intro h a
      have := h (E a)
      rw [← Function.comp_update] at this
      exact (ih _ _).1 this
    · intro h a
      have := (ih (Function.update x i (E.symm a)) X).2 (h _)
      rwa [Function.comp_update, E.apply_symm_apply] at this
  | allSet i p ih =>
    intro x X
    show (∀ P : D → Prop, holds M p (E ∘ x)
        (Function.update (fun i d => X i (E.symm d)) i P)) ↔
      ∀ P : ℕ → Prop, holds standard p x (Function.update X i P)
    have key : ∀ P : ℕ → Prop, Function.update (fun i d => X i (E.symm d)) i (P ∘ E.symm) =
        fun i' d => Function.update X i P i' (E.symm d) := by
      intro P
      funext i' d
      by_cases h : i' = i
      · subst h; simp
      · simp [Function.update_of_ne h]
    constructor
    · intro h P
      have := h (P ∘ E.symm)
      rw [key] at this
      exact (ih _ _).1 this
    · intro h P
      have := (ih x (Function.update X i (P ∘ E))).2 (h _)
      rw [← key] at this
      have e : (P ∘ E) ∘ E.symm = P := by funext d; simp
      rwa [e] at this

end OMA.P_mo_422515

/-- Second-order Peano models are isomorphic to ℕ via numerals, and full semantics transfers along the isomorphism. -/
theorem OMA.solution : type_of% @OMA.S_mo_422515.main := by
  intro p n
  constructor
  · intro h
    have := h ℕ OMA.S_mo_422515.standard OMA.P_mo_422515.peano_standard
    simpa only [OMA.P_mo_422515.numeral_standard] using this
  · intro h D M hM
    exact (OMA.P_mo_422515.transfer M hM p (fun _ => n) (fun _ _ => False)).2 h
