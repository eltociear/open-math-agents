import OMAStatements.S_mo_370597

namespace OMA.P_mo_370597
open OMA.S_mo_370597

theorem tpow {α : Type} [Fintype α] [DecidableEq α] (f : α → α) (k : ℕ) (x y : α) :
    (transfer f ^ k) x y = if f^[k] x = y then 1 else 0 := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Function.iterate_zero, id]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih]
    simp only [transfer, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Function.iterate_succ_apply']

theorem ite10 (p : Prop) [Decidable p] : ((if p then 1 else 0 : ℕ) = 0) ↔ ¬ p := by
  split_ifs <;> simp_all

section
variable {C : Type} {f : Option C → Option C}

theorem iter_none (hf : f none = none) (m : ℕ) : f^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, hf]

theorem mono (hf : f none = none) {x : Option C} {m m' : ℕ} (h : m ≤ m')
    (hm : f^[m] x = none) : f^[m'] x = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply, hm, iter_none hf]

theorem collide [Fintype C] (hf : f none = none) {s : C}
    (hN : f^[Fintype.card C] (some s) ≠ none) :
    ∃ i j, i < j ∧ j ≤ Fintype.card C ∧ f^[i] (some s) = f^[j] (some s) := by
  have hne : ∀ i ≤ Fintype.card C, f^[i] (some s) ≠ none := fun i hi h => hN (mono hf hi h)
  obtain ⟨u, v, huv, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card C + 1) => (f^[i] (some s)).getD s) (by simp)
  have key : ∀ i : Fin (Fintype.card C + 1), f^[i] (some s) = some ((f^[i] (some s)).getD s) := by
    intro i
    cases h : f^[i] (some s) with
    | none => exact absurd h (hne i (Nat.lt_succ_iff.mp i.2))
    | some t => rfl
  have he' : f^[u] (some s) = f^[v] (some s) := by
    rw [key u, key v]
    exact congrArg some he
  rcases Nat.lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with h | h
  · exact ⟨u, v, h, Nat.lt_succ_iff.mp v.2, he'⟩
  · exact ⟨v, u, h, Nat.lt_succ_iff.mp u.2, he'.symm⟩

theorem shift {x : Option C} {i j m : ℕ} (hjm : j ≤ m) (he : f^[i] x = f^[j] x) :
    f^[m] x = f^[(m - j) + i] x := by
  calc f^[m] x = f^[(m - j) + j] x := by rw [Nat.sub_add_cancel hjm]
    _ = f^[m - j] (f^[j] x) := Function.iterate_add_apply _ _ _ _
    _ = f^[m - j] (f^[i] x) := by rw [he]
    _ = f^[(m - j) + i] x := (Function.iterate_add_apply _ _ _ _).symm

theorem live_all [Fintype C] (hf : f none = none) {s : C}
    (hN : f^[Fintype.card C] (some s) ≠ none) : ∀ m, f^[m] (some s) ≠ none := by
  obtain ⟨i, j, hij, hjN, he⟩ := collide hf hN
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m ≤ Fintype.card C
    · exact fun h => hN (mono hf hm h)
    · rw [shift (by omega) he]
      exact ih _ (by omega)

theorem early [Fintype C] (hf : f none = none) {s : C}
    (hN : f^[Fintype.card C] (some s) ≠ none) (P : Option C → Prop) :
    ∀ m, 0 < m → P (f^[m] (some s)) →
      ∃ r, 0 < r ∧ r ≤ Fintype.card C ∧ P (f^[r] (some s)) := by
  obtain ⟨i, j, hij, hjN, he⟩ := collide hf hN
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hP
    by_cases hmN : m ≤ Fintype.card C
    · exact ⟨m, hm, hmN, hP⟩
    · rw [shift (by omega) he] at hP
      exact ih _ (by omega) (by omega) hP

end

variable {a b n : ℕ}

def Q (full : Bool) (s : Config a b n) (k : ℕ) : Prop :=
  ∀ r, 0 < r → r ≤ k → ∀ t, step^[r] (some s) = some t → returned full s t = false

theorem stop_iter (full : Bool) (s : Config a b n) : ∀ k,
    (Q full s k → (stop full s)^[k] (some s) = step^[k] (some s)) ∧
    (¬ Q full s k → (stop full s)^[k] (some s) = none) := by
  have hstop : ∀ y, stop full s y = (step y).filter (fun t => !(returned full s t)) :=
    fun _ => rfl
  intro k
  induction k with
  | zero => exact ⟨fun _ => rfl, fun h => absurd (fun r hr hr0 => by omega) h⟩
  | succ k ih =>
    constructor
    · intro hQ
      have hQk : Q full s k := fun r hr hrk => hQ r hr (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1 hQk, hstop]
      cases h : step (step^[k] (some s)) with
      | none => rfl
      | some t =>
        have := hQ (k + 1) (by omega) le_rfl t (by rw [Function.iterate_succ_apply', h])
        simp [this]
    · intro hQ
      rw [Function.iterate_succ_apply']
      by_cases hQk : Q full s k
      · rw [ih.1 hQk, hstop]
        have : ∃ t, step (step^[k] (some s)) = some t ∧ returned full s t = true := by
          by_contra hcon
          apply hQ
          intro r hr hrk t ht
          rcases Nat.lt_or_ge r (k + 1) with h | h
          · exact hQk r hr (by omega) t ht
          · have hr1 : r = k + 1 := by omega
            subst hr1
            rw [Function.iterate_succ_apply'] at ht
            cases hh : returned full s t
            · rfl
            · exact absurd ⟨t, ht, hh⟩ hcon
        obtain ⟨t, ht, hr⟩ := this
        rw [ht]
        simp [hr]
      · rw [ih.2 hQk, hstop]
        rfl

end OMA.P_mo_370597

open OMA.S_mo_370597 OMA.P_mo_370597 in
/-- Transfer-matrix powers are iterates; surviving N steps means surviving forever and the
first return comes within N steps (pigeonhole), so the maximum is the worst first return time. -/
theorem OMA.solution : type_of% @OMA.S_mo_370597.main := by
  intro a b n full k
  simp only [maximum, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_range, tpow, ite10]
  have hf : ∀ (x : Option (Config a b n)), x = none → step x = none := by
    intro x hx; subst hx; rfl
  have hf0 : step (none : Option (Config a b n)) = none := hf none rfl
  constructor
  · intro H s hs
    have hV := H s (hs _)
    by_contra hno
    have hQ : Q full s (min k (Fintype.card (Config a b n))) := by
      intro r hr hrK t ht
      cases hh : returned full s t
      · rfl
      · exact absurd ⟨r, hr, by omega, t, ht, hh⟩ hno
    have h1 := (stop_iter full s _).1 hQ
    have h2 := hV (min k (Fintype.card (Config a b n))) (by omega)
    rw [h1, if_pos (hs _)] at h2
    omega
  · intro H s hs b' hb'
    have hall := live_all hf0 hs
    obtain ⟨r, hr, hrk, t, ht, hrt⟩ := H s hall
    split_ifs with hstop
    · omega
    · have hQ : Q full s b' := by
        by_contra hQ
        exact hstop ((stop_iter full s b').2 hQ)
      have hrb : b' < r := by
        by_contra hle
        have := hQ r hr (by omega) t ht
        rw [hrt] at this
        exact Bool.noConfusion this
      obtain ⟨r', hr', hr'N, t', ht', hrt'⟩ := early hf0 hs
        (fun y => ∃ t, y = some t ∧ returned full s t = true) r hr ⟨t, ht, hrt⟩
      have hrb' : b' < r' := by
        by_contra hle
        have := hQ r' hr' (by omega) t' ht'
        rw [hrt'] at this
        exact Bool.noConfusion this
      omega
