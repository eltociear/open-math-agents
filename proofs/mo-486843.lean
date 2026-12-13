import OMAStatements.S_mo_486843
import Mathlib

namespace OMA.P_mo_486843
open OMA.S_mo_486843

/-- Matrix unit. -/
def E {n : ℕ} {k : Type} [Field k] (i j : Fin n) : Matrix (Fin n) (Fin n) k :=
  fun a b => if a = i ∧ b = j then 1 else 0

theorem mul_E {n : ℕ} {k : Type} [Field k] (X : Matrix (Fin n) (Fin n) k) (i j a b : Fin n) :
    (X * (E i j : Matrix (Fin n) (Fin n) k)) a b = if b = j then X a i else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : b = j
  · rw [if_pos h, Finset.sum_eq_single i]
    · simp [E, h]
    · intro m _ hm; simp [E, hm]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro m _
    simp [E, h]

theorem E_mul {n : ℕ} {k : Type} [Field k] (X : Matrix (Fin n) (Fin n) k) (i j a b : Fin n) :
    ((E i j : Matrix (Fin n) (Fin n) k) * X) a b = if a = i then X j b else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : a = i
  · rw [if_pos h, Finset.sum_eq_single j]
    · simp [E, h]
    · intro m _ hm; simp [E, hm]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro m _
    simp [E, h]

theorem crit (n : ℕ) (k : Type) [Field k] (S : Set (Matrix (Fin n) (Fin n) k))
    (hS : IsCommSubalg n k S) :
    IsMaxCommSubalg n k S ↔
      ∀ X : Matrix (Fin n) (Fin n) k, IsTraceless X → (∀ A ∈ S, X * A = A * X) → X ∈ S := by
  constructor
  · rintro ⟨_, hmax⟩ X hX hc
    have hT : IsCommSubalg n k {B | ∃ A ∈ S, ∃ c : k, B = A + c • X} := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro B ⟨A, hA, c, rfl⟩
        have h1 : Matrix.trace A = 0 := hS.1 A hA
        have h2 : Matrix.trace X = 0 := hX
        show Matrix.trace (A + c • X) = 0
        rw [Matrix.trace_add, Matrix.trace_smul, h1, h2, smul_zero, add_zero]
      · exact ⟨0, hS.2.1, 0, by simp⟩
      · rintro _ ⟨A, hA, c, rfl⟩ _ ⟨A', hA', c', rfl⟩
        exact ⟨A + A', hS.2.2.1 A hA A' hA', c + c', by rw [add_smul]; abel⟩
      · rintro c _ ⟨A, hA, c', rfl⟩
        exact ⟨c • A, hS.2.2.2.1 c A hA, c * c', by rw [smul_add, smul_smul]⟩
      · rintro _ ⟨A, hA, c, rfl⟩ _ ⟨A', hA', c', rfl⟩
        have h1 : Commute A A' := hS.2.2.2.2 A hA A' hA'
        have h2 : Commute X A := hc A hA
        have h3 : Commute X A' := hc A' hA'
        exact ((h1.add_left (h3.smul_left c)).add_right
          ((h2.symm.smul_right c').add_left (((Commute.refl X).smul_left c).smul_right c'))).eq
    have hsub : S ⊆ {B | ∃ A ∈ S, ∃ c : k, B = A + c • X} := fun A hA => ⟨A, hA, 0, by simp⟩
    have hTS := hmax _ hT hsub
    have hXT : X ∈ {B | ∃ A ∈ S, ∃ c : k, B = A + c • X} := ⟨0, hS.2.1, 1, by simp⟩
    rw [hTS] at hXT
    exact hXT
  · intro h
    exact ⟨hS, fun T hT hsub => Set.Subset.antisymm
      (fun X hX => h X (hT.1 X hX) (fun A hA => hT.2.2.2.2 X hX A (hsub hA))) hsub⟩

theorem tt {n : ℕ} {k : Type} (S : Set (Matrix (Fin n) (Fin n) k)) :
    transposeSubalg (transposeSubalg S) = S := by
  ext B
  show B.transpose.transpose ∈ S ↔ B ∈ S
  rw [Matrix.transpose_transpose]

theorem comm_t {n : ℕ} {k : Type} [Field k] {S : Set (Matrix (Fin n) (Fin n) k)}
    (hS : IsCommSubalg n k S) : IsCommSubalg n k (transposeSubalg S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    have h1 : Matrix.trace A.transpose = 0 := hS.1 _ hA
    show Matrix.trace A = 0
    rw [← Matrix.trace_transpose]; exact h1
  · show (0 : Matrix (Fin n) (Fin n) k).transpose ∈ S
    rw [Matrix.transpose_zero]; exact hS.2.1
  · intro A hA B hB
    show (A + B).transpose ∈ S
    rw [Matrix.transpose_add]; exact hS.2.2.1 _ hA _ hB
  · intro c A hA
    show (c • A).transpose ∈ S
    rw [Matrix.transpose_smul]; exact hS.2.2.2.1 c _ hA
  · intro A hA B hB
    have h := hS.2.2.2.2 _ hA _ hB
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul] at h
    exact (Matrix.transpose_injective h).symm

theorem part2 (n : ℕ) (k : Type) [Field k] (S : Set (Matrix (Fin n) (Fin n) k))
    (h : IsMaxCommSubalg n k S) : IsMaxCommSubalg n k (transposeSubalg S) := by
  obtain ⟨hS, hmax⟩ := h
  refine ⟨comm_t hS, fun T hT hsub => ?_⟩
  have h1 := hmax (transposeSubalg T) (comm_t hT) (fun A hA => by
    apply hsub
    show A.transpose.transpose ∈ S
    rw [Matrix.transpose_transpose]; exact hA)
  rw [← tt T, h1]

theorem part3 (n : ℕ) (k : Type) [Field k] (S : Set (Matrix (Fin n) (Fin n) k))
    (h : IsNilpotentSubalg n k S) : IsNilpotentSubalg n k (transposeSubalg S) := by
  intro B hB
  obtain ⟨m, hm⟩ := h _ hB
  refine ⟨m, ?_⟩
  rw [← Matrix.transpose_pow] at hm
  exact Matrix.transpose_eq_zero.mp hm

section blk
variable {k : Type} [Field k] (R C : Fin 5 → Prop)

theorem blk_mul (hRC : ∀ j, C j → ¬ R j) (A B : Matrix (Fin 5) (Fin 5) k)
    (hA : ∀ i j : Fin 5, ¬ (R i ∧ C j) → A i j = 0)
    (hB : ∀ i j : Fin 5, ¬ (R i ∧ C j) → B i j = 0) : A * B = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases hm : R m
  · rw [hA a m (fun h => hRC m h.2 hm), zero_mul]
  · rw [hB m b (fun h => hm h.1), mul_zero]

theorem blk_comm (hRC : ∀ j, C j → ¬ R j) :
    IsCommSubalg 5 k {A : Matrix (Fin 5) (Fin 5) k | ∀ i j : Fin 5, ¬ (R i ∧ C j) → A i j = 0} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    show Matrix.trace A = 0
    exact Finset.sum_eq_zero (fun i _ => hA i i (fun h => hRC i h.2 h.1))
  · intro i j _; rfl
  · intro A hA B hB i j h
    rw [Matrix.add_apply, hA i j h, hB i j h, add_zero]
  · intro c A hA i j h
    rw [Matrix.smul_apply, hA i j h, smul_zero]
  · intro A hA B hB
    rw [blk_mul R C hRC A B hA hB, blk_mul R C hRC B A hB hA]

theorem blk_nil (hRC : ∀ j, C j → ¬ R j) :
    IsNilpotentSubalg 5 k
      {A : Matrix (Fin 5) (Fin 5) k | ∀ i j : Fin 5, ¬ (R i ∧ C j) → A i j = 0} := by
  intro A hA
  exact ⟨2, by rw [pow_two]; exact blk_mul R C hRC A A hA hA⟩

theorem blk_max (h5 : (5 : k) ≠ 0) (hRC : ∀ j, C j → ¬ R j) (hRC' : ∀ j, ¬ R j → C j)
    (i0 j0 : Fin 5) (hi0 : R i0) (hj0 : C j0) :
    IsMaxCommSubalg 5 k
      {A : Matrix (Fin 5) (Fin 5) k | ∀ i j : Fin 5, ¬ (R i ∧ C j) → A i j = 0} := by
  rw [crit 5 k _ (blk_comm R C hRC)]
  intro X hX hcomm
  have hE : ∀ i j : Fin 5, R i → C j → ∀ a b : Fin 5,
      (if b = j then X a i else 0) = (if a = i then X j b else 0) := by
    intro i j hi hj a b
    have hmem : (E i j : Matrix (Fin 5) (Fin 5) k) ∈
        {A : Matrix (Fin 5) (Fin 5) k | ∀ i j : Fin 5, ¬ (R i ∧ C j) → A i j = 0} := by
      intro a' b' hab
      show (if a' = i ∧ b' = j then (1 : k) else 0) = 0
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hab ⟨hi, hj⟩
    have h := congrFun (congrFun (hcomm _ hmem) a) b
    rw [mul_E, E_mul] at h
    exact h
  have F1 : ∀ a i : Fin 5, R i → a ≠ i → X a i = 0 := by
    intro a i hi hai
    have h := hE i j0 hi hj0 a j0
    rw [if_pos rfl, if_neg hai] at h
    exact h
  have F2 : ∀ j b : Fin 5, C j → b ≠ j → X j b = 0 := by
    intro j b hj hbj
    have h := hE i0 j hi0 hj i0 b
    rw [if_neg hbj, if_pos rfl] at h
    exact h.symm
  have F3 : ∀ i j : Fin 5, R i → C j → X i i = X j j := by
    intro i j hi hj
    have h := hE i j hi hj i j
    rw [if_pos rfl, if_pos rfl] at h
    exact h
  have hdiag : ∀ l : Fin 5, X l l = X i0 i0 := by
    intro l
    by_cases hl : R l
    · rw [F3 l j0 hl hj0, F3 i0 j0 hi0 hj0]
    · rw [F3 i0 l hi0 (hRC' l hl)]
  have htr : Matrix.trace X = ∑ _l : Fin 5, X i0 i0 :=
    Finset.sum_congr rfl (fun l _ => hdiag l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
  have h5' : ((5 : ℕ) : k) ≠ 0 := by exact_mod_cast h5
  have h0 : X i0 i0 = 0 := by
    have hX' : Matrix.trace X = 0 := hX
    rw [hX'] at htr
    exact (mul_eq_zero.mp htr.symm).resolve_left h5'
  intro a b hab
  by_cases e : a = b
  · subst e; rw [hdiag a, h0]
  · by_cases hb : R b
    · exact F1 a b hb e
    · have ha : ¬ R a := fun ha => hab ⟨ha, hRC' b hb⟩
      exact F2 a b (hRC' a ha) (Ne.symm e)

end blk

theorem row_ne {k : Type} [Field k] (P : (Matrix (Fin 5) (Fin 5) k)ˣ) :
    ∃ l : Fin 5, P.1 0 l ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hPQ : P.1 * (P⁻¹).1 = 1 := Units.mul_inv P
  have h := congrFun (congrFun hPQ 0) 0
  rw [Matrix.mul_apply, Finset.sum_eq_zero (fun m _ => by rw [hcon m, zero_mul])] at h
  simp at h

theorem nonconj14 (k : Type) [Field k] :
    ¬ AreConjugate 5 k (blockNilp14 k) (transposeSubalg (blockNilp14 k)) := by
  rintro ⟨P, hP⟩
  have hQP : (P⁻¹).1 * P.1 = 1 := Units.inv_mul P
  have ent : ∀ j : Fin 5, 1 ≤ j.1 → ∃ α : Fin 5 → k, ∀ i l : Fin 5,
      (if i = j then P.1 0 l else 0) = P.1 i 0 * α l := by
    intro j hj
    have hmem : (E j 0 : Matrix (Fin 5) (Fin 5) k) ∈ transposeSubalg (blockNilp14 k) := by
      intro a b hab
      show (if b = j ∧ a = 0 then (1 : k) else 0) = 0
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hab ⟨rfl, hj⟩
    obtain ⟨A, hA, hEq⟩ := (hP _).mp hmem
    have h : (E j 0 : Matrix (Fin 5) (Fin 5) k) * P.1 = P.1 * A := by
      rw [hEq, Matrix.mul_assoc, hQP, Matrix.mul_one]
    refine ⟨fun l => A 0 l, fun i l => ?_⟩
    have h' := congrFun (congrFun h i) l
    rw [E_mul] at h'
    rw [h', Matrix.mul_apply]
    exact Finset.sum_eq_single (0 : Fin 5)
      (fun m _ hm => by rw [hA m l (fun hh => hm (Fin.ext hh.1)), mul_zero])
      (fun hh => absurd (Finset.mem_univ _) hh)
  obtain ⟨l, hl⟩ := row_ne P
  obtain ⟨α1, h1⟩ := ent 1 (by decide)
  obtain ⟨α2, h2⟩ := ent 2 (by decide)
  have a := h1 1 l
  rw [if_pos rfl] at a
  have c := h2 2 l
  rw [if_pos rfl] at c
  have b := h2 1 l
  rw [if_neg (by decide)] at b
  have hP10 : P.1 1 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at a
    exact hl a
  have hα : α2 l = 0 := (mul_eq_zero.mp b.symm).resolve_left hP10
  rw [hα, mul_zero] at c
  exact hl c

theorem nonconj23 (k : Type) [Field k] :
    ¬ AreConjugate 5 k (blockNilp23 k) (transposeSubalg (blockNilp23 k)) := by
  rintro ⟨P, hP⟩
  have hQP : (P⁻¹).1 * P.1 = 1 := Units.inv_mul P
  have ent : ∀ j : Fin 5, 2 ≤ j.1 → ∃ α β : Fin 5 → k, ∀ i l : Fin 5,
      (if i = j then P.1 0 l else 0) = P.1 i 0 * α l + P.1 i 1 * β l := by
    intro j hj
    have hmem : (E j 0 : Matrix (Fin 5) (Fin 5) k) ∈ transposeSubalg (blockNilp23 k) := by
      intro a b hab
      show (if b = j ∧ a = 0 then (1 : k) else 0) = 0
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hab ⟨by decide, hj⟩
    obtain ⟨A, hA, hEq⟩ := (hP _).mp hmem
    have h : (E j 0 : Matrix (Fin 5) (Fin 5) k) * P.1 = P.1 * A := by
      rw [hEq, Matrix.mul_assoc, hQP, Matrix.mul_one]
    refine ⟨fun l => A 0 l, fun l => A 1 l, fun i l => ?_⟩
    have h' := congrFun (congrFun h i) l
    rw [E_mul] at h'
    rw [h', Matrix.mul_apply, Fin.sum_univ_five,
      hA 2 l (fun hh => absurd hh.1 (by decide)), hA 3 l (fun hh => absurd hh.1 (by decide)),
      hA 4 l (fun hh => absurd hh.1 (by decide))]
    ring
  obtain ⟨l, hl⟩ := row_ne P
  obtain ⟨α2, β2, h2⟩ := ent 2 (by decide)
  obtain ⟨α3, β3, h3⟩ := ent 3 (by decide)
  obtain ⟨α4, β4, h4⟩ := ent 4 (by decide)
  have e22 := h2 2 l
  rw [if_pos rfl] at e22
  have e23 := h3 2 l
  rw [if_neg (by decide)] at e23
  have e33 := h3 3 l
  rw [if_pos rfl] at e33
  have e24 := h4 2 l
  rw [if_neg (by decide)] at e24
  have e34 := h4 3 l
  rw [if_neg (by decide)] at e34
  have e44 := h4 4 l
  rw [if_pos rfl] at e44
  have hαD : α4 l * (P.1 2 0 * P.1 3 1 - P.1 3 0 * P.1 2 1) = 0 := by
    linear_combination (-(P.1 3 1)) * e24 + P.1 2 1 * e34
  have hβD : β4 l * (P.1 2 0 * P.1 3 1 - P.1 3 0 * P.1 2 1) = 0 := by
    linear_combination P.1 3 0 * e24 - P.1 2 0 * e34
  have hpD : P.1 0 l * (P.1 2 0 * P.1 3 1 - P.1 3 0 * P.1 2 1) = 0 := by
    linear_combination (P.1 2 0 * P.1 3 1 - P.1 3 0 * P.1 2 1) * e44 + P.1 4 0 * hαD +
      P.1 4 1 * hβD
  have hD : P.1 2 0 * P.1 3 1 - P.1 3 0 * P.1 2 1 = 0 := (mul_eq_zero.mp hpD).resolve_left hl
  have hpp : P.1 0 l * P.1 0 l =
      (α2 l * β3 l - α3 l * β2 l) * (P.1 2 0 * P.1 3 1 - P.1 3 0 * P.1 2 1) := by
    linear_combination (P.1 3 0 * α3 l + P.1 3 1 * β3 l) * e22 + P.1 0 l * e33 -
      (P.1 3 0 * α2 l + P.1 3 1 * β2 l) * e23
  rw [hD, mul_zero] at hpp
  exact hl (mul_self_eq_zero.mp hpp)

/-- Diagonal entries `1` at `i`, `-1` at `j`. -/
def dd {k : Type} [Field k] (i j : Fin 5) : Fin 5 → k :=
  fun l => if l = i then 1 else if l = j then -1 else 0

theorem diag_comm (k : Type) [Field k] : IsCommSubalg 5 k (diagTraceless5 k) := by
  have hd : ∀ A ∈ diagTraceless5 k, A = Matrix.diagonal (fun i => A i i) := by
    intro A hA
    ext i j
    by_cases h : i = j
    · subst h; rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ h, hA.1 i j h]
  refine ⟨fun A hA => hA.2, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun i j _ => rfl, Matrix.trace_zero _ _⟩
  · intro A hA B hB
    refine ⟨fun i j h => ?_, ?_⟩
    · rw [Matrix.add_apply, hA.1 i j h, hB.1 i j h, add_zero]
    · rw [Matrix.trace_add, hA.2, hB.2, add_zero]
  · intro c A hA
    refine ⟨fun i j h => ?_, ?_⟩
    · rw [Matrix.smul_apply, hA.1 i j h, smul_zero]
    · rw [Matrix.trace_smul, hA.2, smul_zero]
  · intro A hA B hB
    have eA := hd A hA
    have eB := hd B hB
    generalize (fun i => A i i) = a at eA
    generalize (fun i => B i i) = b at eB
    rw [eA, eB, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _

theorem diag_max (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    IsMaxCommSubalg 5 k (diagTraceless5 k) := by
  rw [crit 5 k _ (diag_comm k)]
  intro X hX hcomm
  refine ⟨fun i j hij => ?_, hX⟩
  have hdj : dd (k := k) i j j = -1 := by simp [dd, Ne.symm hij]
  have hdi : dd (k := k) i j i = 1 := by simp [dd]
  have hmem : Matrix.diagonal (dd (k := k) i j) ∈ diagTraceless5 k := by
    refine ⟨fun a b hab => Matrix.diagonal_apply_ne _ hab, ?_⟩
    rw [Matrix.trace_diagonal]
    have e : ∀ l : Fin 5, dd (k := k) i j l =
        (if l = i then (1 : k) else 0) + (if l = j then (-1 : k) else 0) := by
      intro l
      by_cases h1 : l = i
      · subst h1; simp [dd, hij]
      · simp [dd, h1]
    rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp
  have h := congrFun (congrFun (hcomm _ hmem) i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hdj, hdi] at h
  have h' : 2 * X i j = 0 := by linear_combination -h
  exact (mul_eq_zero.mp h').resolve_left h2

theorem diag_t (k : Type) [Field k] :
    transposeSubalg (diagTraceless5 k) = diagTraceless5 k := by
  ext B
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j hij => h1 j i (Ne.symm hij), by rw [← Matrix.trace_transpose]; exact h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j hij => h1 j i (Ne.symm hij), by rw [Matrix.trace_transpose]; exact h2⟩

end OMA.P_mo_486843

open OMA.S_mo_486843 OMA.P_mo_486843 in
/-- Maximality is equivalent to containing the traceless centraliser; block algebras square to zero and their centraliser is computed with matrix units; non-conjugacy follows by comparing the column spaces of matrix units; the diagonal case uses diagonal test matrices. -/
theorem OMA.solution : type_of% @OMA.S_mo_486843.main := by
  refine ⟨crit, part2, part3, ?_, ?_, ?_⟩
  · intro k _ h5
    have hRC : ∀ j : Fin 5, 1 ≤ j.1 → ¬ j.1 = 0 := fun j h => by omega
    have hRC' : ∀ j : Fin 5, ¬ j.1 = 0 → 1 ≤ j.1 := fun j h => by omega
    have hmax : IsMaxCommSubalg 5 k (blockNilp14 k) :=
      blk_max (fun i => i.1 = 0) (fun j => 1 ≤ j.1) h5 hRC hRC' 0 1 rfl (by decide)
    have hnil : IsNilpotentSubalg 5 k (blockNilp14 k) :=
      blk_nil (fun i => i.1 = 0) (fun j => 1 ≤ j.1) hRC
    exact ⟨hmax, hnil, part2 _ _ _ hmax, part3 _ _ _ hnil, nonconj14 k⟩
  · intro k _ h5
    have hRC : ∀ j : Fin 5, 2 ≤ j.1 → ¬ j.1 ≤ 1 := fun j h => by omega
    have hRC' : ∀ j : Fin 5, ¬ j.1 ≤ 1 → 2 ≤ j.1 := fun j h => by omega
    have hmax : IsMaxCommSubalg 5 k (blockNilp23 k) :=
      blk_max (fun i => i.1 ≤ 1) (fun j => 2 ≤ j.1) h5 hRC hRC' 0 2 (by decide) (by decide)
    have hnil : IsNilpotentSubalg 5 k (blockNilp23 k) :=
      blk_nil (fun i => i.1 ≤ 1) (fun j => 2 ≤ j.1) hRC
    exact ⟨hmax, hnil, part2 _ _ _ hmax, part3 _ _ _ hnil, nonconj23 k⟩
  · intro k _ h2
    exact ⟨diag_max k h2, diag_t k⟩
