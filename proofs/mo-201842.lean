import OMAStatements.S_mo_201842
import Mathlib

namespace OMA.P_mo_201842
open OMA.S_mo_201842

theorem add0 {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B) (hf : IsAddHom f) :
    f 0 = 0 := by
  have h := hf 0 0
  simpa using h

theorem addsub {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B) (hf : IsAddHom f)
    (x y : A) : f (x - y) = f x - f y :=
  map_sub (AddMonoidHom.mk' f hf) x y

theorem iso_comp {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {f : A → B} {g : B → C} (hf : IsGroupIso f) (hg : IsGroupIso g) :
    IsGroupIso (fun x => g (f x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    show g (f (x + y)) = g (f x) + g (f y)
    rw [hf.1, hg.1]
  · intro a1 a2 h
    exact hf.2.1 _ _ (hg.2.1 _ _ h)
  · intro c
    obtain ⟨b, rfl⟩ := hg.2.2 c
    obtain ⟨a, rfl⟩ := hf.2.2 b
    exact ⟨a, rfl⟩

theorem iso_id {A : Type} [AddCommGroup A] : IsGroupIso (fun x : A => x) :=
  ⟨fun _ _ => rfl, fun _ _ h => h, fun b => ⟨b, rfl⟩⟩

/-- Vanishing of all higher groups `H m i`, `i ≥ 1`. -/
def Pred (H : Int → Nat → Type) [∀ m i, AddCommGroup (H m i)] (m : Int) : Prop :=
  ∀ i : Nat, 1 ≤ i → ∀ x : H m i, x = 0

/-- Existence of an isomorphism `H 0 0 ≅ H m 0`. -/
def HasIso (H : Int → Nat → Type) [∀ m i, AddCommGroup (H m i)] (m : Int) : Prop :=
  ∃ φ : H 0 0 → H m 0, IsGroupIso φ

end OMA.P_mo_201842

open OMA.S_mo_201842 OMA.P_mo_201842

/-- A diagram chase in the long exact sequence: vanishing of `E m i` propagates vanishing of `H m i`
upward in `m` (for `m ≤ c - 1`, and for all `m` when `i ≠ c - 1`), surjectivity of `β m 0` for
`m ≤ 0` propagates it downward, and the isomorphism/short-exactness claims follow from exactness. -/
theorem OMA.solution : type_of% @OMA.S_mo_201842.main := by
  intro c H E _ _ α β δ hc hLES hE hH0 hβsurj
  obtain ⟨hα, hβ, hδ, hαinj, exA, exB, exC⟩ := hLES
  obtain ⟨hE0, hEi, hEc⟩ := hE
  have Eall : ∀ (m : Int) (i : Nat), 1 ≤ i → (i ≠ c - 1 ∨ m < (c : Int)) → ∀ x : E m i, x = 0 := by
    intro m i hi h x
    by_cases hic : i = c - 1
    · subst hic
      rcases h with h | h
      · exact absurd rfl h
      · exact hEc m h x
    · exact hEi m i hi hic x
  have up : ∀ (m : Int) (i : Nat), (∀ x : H (m - 1) i, x = 0) → (∀ x : E m i, x = 0) →
      ∀ x : H m i, x = 0 := by
    intro m i hH' hE' x
    have h1 : β m i x = 0 := hE' _
    obtain ⟨a, rfl⟩ := (exA m i x).1 h1
    rw [hH' a]
    exact add0 _ (hα m i)
  have down : ∀ (m : Int) (i : Nat), (∀ x : H m (i + 1), x = 0) → (∀ e : E m i, δ m i e = 0) →
      ∀ a : H (m - 1) (i + 1), a = 0 := by
    intro m i hH' hδ0 a
    have h1 : α m (i + 1) a = 0 := hH' _
    obtain ⟨e, rfl⟩ := (exC m i a).1 h1
    exact hδ0 e
  have δzero : ∀ (m : Int) (i : Nat), m ≤ 0 → ∀ e : E m i, δ m i e = 0 := by
    intro m i hm e
    cases i with
    | zero =>
      obtain ⟨x, hx⟩ := hβsurj m e hm
      exact (exB m 0 e).2 ⟨x, hx⟩
    | succ j =>
      rw [Eall m (j + 1) (by omega) (Or.inr (by omega)) e]
      exact add0 _ (hδ m (j + 1))
  have P0 : Pred H 0 := fun i hi x => hH0 i hi x
  have stepUp : ∀ m : Int, 1 ≤ m → m ≤ (c : Int) - 1 → Pred H (m - 1) → Pred H m :=
    fun m h1 h2 hp i hi => up m i (hp i hi) (Eall m i hi (Or.inr (by omega)))
  have stepDown : ∀ m : Int, m ≤ 0 → Pred H m → Pred H (m - 1) := by
    intro m hm hp i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact down m j (hp (j + 1) hi) (δzero m j hm)
  have upAll : ∀ n : Nat, ∀ k : Int, k = (n : Int) → k ≤ (c : Int) - 1 → Pred H k := by
    intro n
    induction n with
    | zero =>
      intro k hk _
      have hk0 : k = 0 := by omega
      rw [hk0]
      exact P0
    | succ n ih =>
      intro k hk hkc
      exact stepUp k (by omega) hkc (ih (k - 1) (by omega) (by omega))
  have downAll : ∀ n : Nat, ∀ k : Int, k = -(n : Int) → Pred H k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      rw [hk0]
      exact P0
    | succ n ih =>
      intro k hk
      have h1 := stepDown (k + 1) (by omega) (ih (k + 1) (by omega))
      rw [add_sub_cancel_right] at h1
      exact h1
  have part2 : ∀ k : Int, k ≤ ((c - 1 : Nat) : Int) → Pred H k := by
    intro k hk
    rcases le_total 0 k with h0 | h0
    · exact upAll k.toNat k (by omega) (by omega)
    · exact downAll k.natAbs k (by omega)
  have part3aux : ∀ n : Nat, ∀ k : Int, k = (c : Int) - 1 + n → ∀ i : Nat, 1 ≤ i → i ≠ c - 1 →
      ∀ x : H k i, x = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk i hi _
      exact part2 k (by omega) i hi
    | succ n ih =>
      intro k hk i hi hne
      exact up k i (ih (k - 1) (by omega) i hi hne) (hEi k i hi hne)
  have part3 : ∀ (k : Int) (i : Nat), 1 ≤ i → i ≠ c - 1 → ∀ x : H k i, x = 0 := by
    intro k i hi hne
    by_cases hk : k ≤ ((c - 1 : Nat) : Int)
    · exact part2 k hk i hi
    · exact part3aux (k - ((c : Int) - 1)).toNat k (by omega) i hi hne
  have isoα : ∀ m : Int, 1 ≤ m → IsGroupIso (α m 0) :=
    fun m hm => ⟨hα m 0, hαinj m, fun b => (exA m 0 b).1 (hE0 m hm _)⟩
  have stepIso : ∀ m : Int, 1 ≤ m → HasIso H (m - 1) → HasIso H m := by
    rintro m hm ⟨φ, hφ⟩
    exact ⟨fun x => α m 0 (φ x), iso_comp hφ (isoα m hm)⟩
  have isoAll : ∀ n : Nat, ∀ k : Int, k = (n : Int) → HasIso H k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      rw [hk0]
      exact ⟨fun x => x, iso_id⟩
    | succ n ih =>
      intro k hk
      exact stepIso k (by omega) (ih (k - 1) (by omega))
  have ses : ∀ m : Int, m ≤ 0 → IsShortExact (α m 0) (β m 0) :=
    fun m hm => ⟨hα m 0, hβ m 0, hαinj m, exA m 0, fun e => hβsurj m e hm⟩
  have injα : ∀ (m : Int) (j i : Nat), j + 1 = i → (∀ e : E m j, δ m j e = 0) →
      ∀ a1 a2 : H (m - 1) i, α m i a1 = α m i a2 → a1 = a2 := by
    intro m j i hji hδ0 a1 a2 h
    subst hji
    have hsub : α m (j + 1) (a1 - a2) = 0 := by
      rw [addsub _ (hα m (j + 1)), h, sub_self]
    obtain ⟨e, he⟩ := (exC m j _).1 hsub
    rw [hδ0 e] at he
    exact sub_eq_zero.mp he.symm
  have Ez : ∀ m : Int, (c : Int) ≤ m → ∀ j : Nat, j + 1 = c - 1 → ∀ e : E m j, e = 0 := by
    intro m hm j hj e
    by_cases hj0 : j = 0
    · subst hj0
      exact hE0 m (by omega) e
    · exact hEi m j (by omega) (by omega) e
  have surjβ : ∀ m : Int, (c : Int) ≤ m → ∀ e : E m (c - 1), ∃ b : H m (c - 1), β m (c - 1) b = e := by
    intro m hm e
    exact (exB m (c - 1) e).1 (part3 (m - 1) (c - 1 + 1) (by omega) (by omega) _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact isoAll n n rfl
  · intro k i hk hi
    exact part2 k hk i hi
  · intro k i hi hne
    exact part3 k i hi hne
  · refine ⟨isoα 1 (by norm_num), ?_, ses 0 le_rfl, ?_, ses⟩
    · intro i hi
      exact part2 1 (by omega) i hi
    · intro i hi
      exact part2 (-1) (by omega) i hi
  · refine ⟨?_, ?_⟩
    · intro m hm
      refine ⟨hα m (c - 1), hβ m (c - 1), ?_, exA m (c - 1), surjβ m hm⟩
      exact injα m (c - 2) (c - 1) (by omega) (fun e => by
        rw [Ez m hm (c - 2) (by omega) e]
        exact add0 _ (hδ m (c - 2)))
    · refine ⟨hβ _ _, ?_, surjβ c le_rfl⟩
      intro a1 a2 h
      have hsub : β (c : Int) (c - 1) (a1 - a2) = 0 := by
        rw [addsub _ (hβ _ _), h, sub_self]
      obtain ⟨a, ha⟩ := (exA (c : Int) (c - 1) _).1 hsub
      rw [part2 ((c : Int) - 1) (by omega) (c - 1) (by omega) a, add0 _ (hα _ _)] at ha
      exact sub_eq_zero.mp ha.symm
