import OMAStatements.S_mo_363844
import Mathlib

namespace OMA.P_mo_363844
open OMA.S_mo_363844

theorem cyc_pow (A : E1Algebra) (n : Nat) (x : CycBar A n) :
    ∀ k, k ≤ n + 1 → ∀ (j : Fin (n + 1)) (m : Nat) (hm : m < n + 1),
      (m + k = j.val ∨ m + k = j.val + (n + 1)) → cyclicPow A k x j = x ⟨m, hm⟩ := by
  intro k
  induction k with
  | zero =>
    intro _ j m hm h
    have : j = ⟨m, hm⟩ := Fin.ext (by simp only; omega)
    subst this; rfl
  | succ k ih =>
    intro hk j m hm h
    show cyclicOp A (cyclicPow A k x) j = _
    unfold cyclicOp
    split_ifs with hj
    · exact ih (by omega) _ m hm (by simp; omega)
    · exact ih (by omega) _ m hm (by simp; omega)

theorem ite_fst {A B : E1Algebra} (c : Prop) [Decidable c] (p q : (tensorAlg A B).Carrier) :
    Prod.fst (α := A.Carrier) (β := B.Carrier) (@ite (tensorAlg A B).Carrier c _ p q) =
      if c then Prod.fst (α := A.Carrier) (β := B.Carrier) p
      else Prod.fst (α := A.Carrier) (β := B.Carrier) q := by split <;> rfl

theorem ite_snd {A B : E1Algebra} (c : Prop) [Decidable c] (p q : (tensorAlg A B).Carrier) :
    Prod.snd (α := A.Carrier) (β := B.Carrier) (@ite (tensorAlg A B).Carrier c _ p q) =
      if c then Prod.snd (α := A.Carrier) (β := B.Carrier) p
      else Prod.snd (α := A.Carrier) (β := B.Carrier) q := by split <;> rfl

theorem dite_fst {A B : E1Algebra} (c : Prop) [Decidable c] (p : c → (tensorAlg A B).Carrier)
    (q : ¬ c → (tensorAlg A B).Carrier) :
    Prod.fst (α := A.Carrier) (β := B.Carrier) (@dite (tensorAlg A B).Carrier c _ p q) =
      if h : c then Prod.fst (α := A.Carrier) (β := B.Carrier) (p h)
      else Prod.fst (α := A.Carrier) (β := B.Carrier) (q h) := by split <;> rfl

theorem dite_snd {A B : E1Algebra} (c : Prop) [Decidable c] (p : c → (tensorAlg A B).Carrier)
    (q : ¬ c → (tensorAlg A B).Carrier) :
    Prod.snd (α := A.Carrier) (β := B.Carrier) (@dite (tensorAlg A B).Carrier c _ p q) =
      if h : c then Prod.snd (α := A.Carrier) (β := B.Carrier) (p h)
      else Prod.snd (α := A.Carrier) (β := B.Carrier) (q h) := by split <;> rfl

def B2 : E1Algebra where
  Carrier := List Bool
  one := []
  mul := fun a b => a ++ b
  mul_assoc := fun a b c => List.append_assoc a b c
  one_mul := fun a => List.nil_append a
  mul_one := fun a => List.append_nil a

end OMA.P_mo_363844

open OMA.S_mo_363844 OMA.P_mo_363844 in
/-- Componentwise maps commute with all structure maps by unfolding; t^(n+1) = id by tracking
indices; HH₀ of the product splits using units to move single-factor relations. -/
theorem OMA.solution : type_of% @OMA.S_mo_363844.main := by
  refine ⟨?_, ?_, ⟨B2, [true], [false], by show [true] ++ [false] ≠ [false] ++ [true]; decide⟩⟩
  · intro A B n
    refine ⟨fun x => rfl, fun p => rfl, ?_, ?_, ?_, ?_⟩
    · intro i x
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
        simp only [cycPhi, face, ite_fst, ite_snd, dite_fst, dite_snd] <;> rfl
    · intro i x
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
        simp only [cycPhi, degen, ite_fst, ite_snd, dite_fst, dite_snd] <;> rfl
    · intro x
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
        simp only [cycPhi, cyclicOp, ite_fst, ite_snd, dite_fst, dite_snd] <;> rfl
    · intro x
      funext j
      exact cyc_pow A n x (n + 1) le_rfl j j.val j.isLt (Or.inr rfl)
  · intro A B
    let f : HH0 (tensorAlg A B) → HH0 A × HH0 B :=
      Quot.lift (fun x => (Quot.mk _ x.1, Quot.mk _ x.2)) (by
        rintro x y ⟨u, v, hx, hy⟩
        refine Prod.ext (Quot.sound ⟨u.1, v.1, ?_, ?_⟩) (Quot.sound ⟨u.2, v.2, ?_, ?_⟩) <;>
          simp [hx, hy, tensorAlg])
    let g : HH0 A × HH0 B → HH0 (tensorAlg A B) := fun p =>
      Quot.lift₂ (fun a b => Quot.mk (HH0Rel (tensorAlg A B)) (a, b))
        (by
          rintro a b₁ b₂ ⟨u, v, h1, h2⟩
          refine Quot.sound ⟨(a, u), (A.one, v), ?_, ?_⟩ <;>
            simp [tensorAlg, h1, h2, A.mul_one, A.one_mul])
        (by
          rintro a₁ a₂ b ⟨u, v, h1, h2⟩
          refine Quot.sound ⟨(u, b), (v, B.one), ?_, ?_⟩ <;>
            simp [tensorAlg, h1, h2, B.mul_one, B.one_mul])
        p.1 p.2
    refine ⟨f, ⟨g, ?_, ?_⟩, fun a b => rfl⟩
    · intro x
      induction x using Quot.ind
      rfl
    · rintro ⟨qa, qb⟩
      induction qa using Quot.ind
      induction qb using Quot.ind
      rfl
