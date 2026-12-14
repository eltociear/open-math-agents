import OMAStatements.S_mo_335622
import Mathlib.Tactic

namespace OMA.P_mo_335622
open OMA.S_mo_335622

theorem restrict_sum {n : ℕ} (a : Fin n → Fin n → ℕ) (J : Finset (Fin n)) (d : Fin n → ℤ)
    (hd : ∀ i, i ∉ J → d i = 0) :
    (∑ i : Fin n, ∑ j : Fin n, (restrictArrows a J i j : ℤ) * d i * d j) =
    ∑ i : Fin n, ∑ j : Fin n, (a i j : ℤ) * d i * d j := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ J
  · by_cases hj : j ∈ J
    · simp [restrictArrows, hi, hj]
    · simp [restrictArrows, hi, hj, hd j hj]
  · simp [restrictArrows, hi, hd i hi]

theorem ssum {n : ℕ} (f : Fin n → Fin n → ℤ) (i j : Fin n) :
    (∑ k : Fin n, ∑ l : Fin n,
      f k l * (if k = i then (1 : ℤ) else 0) * (if l = j then (1 : ℤ) else 0)) = f i j := by
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro l _ hl; simp [hl]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem dsum {n : ℕ} (f : Fin n → Fin n → ℤ) (i j : Fin n) :
    (∑ k : Fin n, ∑ l : Fin n,
      f k l * ((if k = i then (1 : ℤ) else 0) + (if k = j then (1 : ℤ) else 0)) *
      ((if l = i then (1 : ℤ) else 0) + (if l = j then (1 : ℤ) else 0))) =
      f i i + f i j + f j i + f j j := by
  have e : ∀ k l : Fin n,
      f k l * ((if k = i then (1 : ℤ) else 0) + (if k = j then (1 : ℤ) else 0)) *
      ((if l = i then (1 : ℤ) else 0) + (if l = j then (1 : ℤ) else 0)) =
      f k l * (if k = i then (1 : ℤ) else 0) * (if l = i then (1 : ℤ) else 0) +
      f k l * (if k = i then (1 : ℤ) else 0) * (if l = j then (1 : ℤ) else 0) +
      f k l * (if k = j then (1 : ℤ) else 0) * (if l = i then (1 : ℤ) else 0) +
      f k l * (if k = j then (1 : ℤ) else 0) * (if l = j then (1 : ℤ) else 0) := by
    intro k l; ring
  simp only [e, Finset.sum_add_distrib, ssum]

theorem sqsum {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (∑ k : Fin n, ((if k = i then (1 : ℤ) else 0) + (if k = j then (1 : ℤ) else 0)) ^ 2) = 2 := by
  have e : ∀ k : Fin n,
      ((if k = i then (1 : ℤ) else 0) + (if k = j then (1 : ℤ) else 0)) ^ 2 =
      (if k = i then (1 : ℤ) else 0) + (if k = j then (1 : ℤ) else 0) := by
    intro k
    by_cases h1 : k = i
    · subst h1; simp [hij]
    · by_cases h2 : k = j
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  norm_num

theorem tree {k : Type} [Field k] {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) (c : Fin (n + 1) → k) :
    ∀ m : ℕ, ∃ z : Fin (n + 1) → k,
      ∀ i : Fin (n + 1), i ≠ 0 → i.val < m → c i = z i - z (p i) := by
  intro m
  induction m with
  | zero => exact ⟨fun _ => 0, fun i _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    by_cases hm : m < n + 1
    · by_cases hm0 : (⟨m, hm⟩ : Fin (n + 1)) = 0
      · refine ⟨z, fun i hi him => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp him with h | h
        · exact hz i hi h
        · exfalso; apply hi; rw [← hm0]; exact Fin.ext h
      · refine ⟨Function.update z ⟨m, hm⟩ (c ⟨m, hm⟩ + z (p ⟨m, hm⟩)), fun i hi him => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp him with h | h
        · have h1 : i ≠ ⟨m, hm⟩ := fun e => by rw [e] at h; exact Nat.lt_irrefl _ h
          have h2 : p i ≠ ⟨m, hm⟩ := fun e => by
            have := hp i hi
            rw [e] at this
            exact Nat.lt_irrefl _ (Nat.lt_trans (Fin.lt_def.mp this) h)
          rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hz i hi h
        · have h1 : i = ⟨m, hm⟩ := Fin.ext h
          subst h1
          have h2 : p ⟨m, hm⟩ ≠ ⟨m, hm⟩ := ne_of_lt (hp _ hi)
          rw [Function.update_self, Function.update_of_ne h2]
          ring
    · refine ⟨z, fun i hi _ => hz i hi ?_⟩
      exact Nat.lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hm)

theorem sq4_form (d : Fin 4 → ℕ) :
    2 * titsForm sq4Arrows sq4Rels (fun i => (d i : ℤ)) =
      ((d 0 : ℤ) - d 1) ^ 2 + ((d 0 : ℤ) - d 2) ^ 2 + ((d 3 : ℤ) - d 1) ^ 2 +
      ((d 3 : ℤ) - d 2) ^ 2 + 2 * (d 0 * d 3) := by
  simp [titsForm, Fin.sum_univ_four, sq4Arrows, sq4Rels]
  ring

theorem sq_le_two {x : ℤ} (h : x ^ 2 ≤ 2) : -1 ≤ x ∧ x ≤ 1 :=
  ⟨by nlinarith, by nlinarith⟩

theorem sq4_pos (a b c e : ℕ)
    (h : ((a : ℤ) - b) ^ 2 + ((a : ℤ) - c) ^ 2 + ((e : ℤ) - b) ^ 2 + ((e : ℤ) - c) ^ 2 +
      2 * ((a : ℤ) * e) ≤ 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 := by
  have n1 := sq_nonneg ((a : ℤ) - b)
  have n2 := sq_nonneg ((a : ℤ) - c)
  have n3 := sq_nonneg ((e : ℤ) - b)
  have n4 := sq_nonneg ((e : ℤ) - c)
  have p0 : (0 : ℤ) ≤ (a : ℤ) * e := by positivity
  have s1 : ((a : ℤ) - b) ^ 2 = 0 := by linarith
  have s2 : ((a : ℤ) - c) ^ 2 = 0 := by linarith
  have s3 : ((e : ℤ) - b) ^ 2 = 0 := by linarith
  have s4 : (a : ℤ) * e = 0 := by linarith
  have t1 : (a : ℤ) - b = 0 := by simpa using s1
  have t2 : (a : ℤ) - c = 0 := by simpa using s2
  have t3 : (e : ℤ) - b = 0 := by simpa using s3
  have t4 : (a : ℤ) = 0 := by
    have : (a : ℤ) * a = 0 := by
      have : (e : ℤ) = a := by linarith
      rw [this] at s4; exact s4
    exact mul_self_eq_zero.mp this
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem sq4_root (a b c e : ℕ)
    (h : ((a : ℤ) - b) ^ 2 + ((a : ℤ) - c) ^ 2 + ((e : ℤ) - b) ^ 2 + ((e : ℤ) - c) ^ 2 +
      2 * ((a : ℤ) * e) = 2) : a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 := by
  have n1 := sq_nonneg ((a : ℤ) - b)
  have n2 := sq_nonneg ((a : ℤ) - c)
  have n3 := sq_nonneg ((e : ℤ) - b)
  have n4 := sq_nonneg ((e : ℤ) - c)
  have p0 : (0 : ℤ) ≤ (a : ℤ) * e := by positivity
  have hae : (a : ℤ) * e ≤ 1 := by linarith
  have c1 := sq_le_two (x := (a : ℤ) - b) (by linarith)
  have c2 := sq_le_two (x := (a : ℤ) - c) (by linarith)
  have c3 := sq_le_two (x := (e : ℤ) - b) (by linarith)
  have c4 := sq_le_two (x := (e : ℤ) - c) (by linarith)
  have ha : a ≤ 2 := by
    by_contra hc
    have h3 : (3 : ℤ) ≤ a := by exact_mod_cast not_le.mp hc
    have h1 : (1 : ℤ) ≤ e := by linarith [c1.1, c1.2, c3.1, c3.2]
    have : (3 : ℤ) * 1 ≤ a * e := mul_le_mul h3 h1 (by norm_num) (by linarith)
    linarith
  have he : e ≤ 2 := by
    by_contra hc
    have h3 : (3 : ℤ) ≤ e := by exact_mod_cast not_le.mp hc
    have h1 : (1 : ℤ) ≤ a := by linarith [c1.1, c1.2, c3.1, c3.2]
    have : (1 : ℤ) * 3 ≤ a * e := mul_le_mul h1 h3 (by norm_num) (by linarith)
    linarith
  have hb : b ≤ 3 := by omega
  have hc : c ≤ 3 := by omega
  clear n1 n2 n3 n4 p0 hae c1 c2 c3 c4
  interval_cases a <;> interval_cases e <;> interval_cases b <;> interval_cases c <;>
    simp_all

end OMA.P_mo_335622

open OMA.S_mo_335622 OMA.P_mo_335622 in
/-- Termwise comparison for the restricted Tits form, the vector e_i + e_j for the Kronecker obstruction, explicit potentials for the cocycles, a sum-of-squares form for the square quiver, and induction along the tree order. -/
theorem OMA.solution : type_of% @OMA.S_mo_335622.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n a r J d hd
    simp only [titsForm]
    rw [restrict_sum a J d hd, restrict_sum r J d hd]
  · intro n a r i j hij hii hjj hji hij2 rii rjj rij rji hwp
    have h := hwp (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) ⟨i, by simp⟩
    simp only [titsForm, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
    have e1 := dsum (fun k l => (a k l : ℤ)) i j
    have e2 := dsum (fun k l => (r k l : ℤ)) i j
    beta_reduce at e1 e2
    rw [sqsum i j hij, e1, e2] at h
    simp only [hii, hjj, hji, rii, rjj, rij, rji] at h
    have : (2 : ℤ) ≤ a i j := by exact_mod_cast hij2
    push_cast at h
    linarith
  · intro k _ c01 c02 c41 c42 c13 c23 ⟨h1, h2⟩
    refine ⟨0, c01, c02, c13 + c01, c01 - c41, by ring, by ring, by ring, ?_, by ring, ?_⟩
    · linear_combination h1 - h2
    · linear_combination -h1
  · intro i hi k hk j hij hjk
    by_contra hj
    have hall : ∀ j : Fin 5, j ∉ ({0, 1, 2, 4} : Finset (Fin 5)) → j = 3 := by decide
    have hj3 : j = 3 := hall j hj
    subst hj3
    have hne : ∀ c : Fin 5, ¬ HasEdge ex5Arrows 3 c := by
      unfold HasEdge ex5Arrows; decide
    have hk3 : k = 3 := by
      rcases Relation.ReflTransGen.cases_head hjk with h | ⟨c, hc, -⟩
      · exact h.symm
      · exact absurd hc (hne c)
    subst hk3
    revert hk; decide
  · intro k _ ⟨z0, z1, z2, z4, h1, h2, h3, h4⟩
    have : (1 : k) = 0 := by linear_combination h1 - h2 - h3 + h4
    exact one_ne_zero this
  · intro h
    have := h ![1, 1, 1, 0, 1] ⟨0, by simp⟩
    revert this
    simp [titsForm, Fin.sum_univ_five, ex5Arrows, ex5Rels]
  · unfold IsTriangular sq4Arrows; decide
  · intro k _ c01 c02 c13 c23 h1
    refine ⟨0, c01, c02, c13 + c01, by ring, by ring, by ring, ?_⟩
    unfold IsSq4Deriv at h1
    linear_combination -h1
  · intro d ⟨i, hi⟩
    have h := sq4_form d
    by_contra hneg
    have hq : titsForm sq4Arrows sq4Rels (fun i => (d i : ℤ)) ≤ 0 := not_lt.mp hneg
    obtain ⟨h0, h1, h2, h3⟩ := sq4_pos (d 0) (d 1) (d 2) (d 3) (by linarith)
    have hall : ∀ j : Fin 4, d j = 0 := by
      intro j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    have := hall i
    omega
  · intro d ⟨_, hq⟩
    have h := sq4_form d
    rw [hq] at h
    exact sq4_root (d 0) (d 1) (d 2) (d 3) (by linarith)
  · intro k _ n p hp c
    obtain ⟨z, hz⟩ := tree p hp c (n + 1)
    exact ⟨z, fun i hi => hz i hi i.isLt⟩
