import OMAStatements.S_mo_406669
namespace OMA.P_mo_406669
open OMA.S_mo_406669

def A : Conic := !![1, 0, 0; 0, 0, 0; 0, 0, 1]
def B : Conic := !![0, 0, 0; 0, 1, 0; 0, 0, 1]

lemma ker_iff (p : Fin 2 → ℂ) (x : Fin 3 → ℂ) :
    (member A B p).mulVec x = 0 ↔
      p 0 * x 0 = 0 ∧ p 1 * x 1 = 0 ∧ (p 0 + p 1) * x 2 = 0 := by
  have h : (member A B p).mulVec x = ![p 0 * x 0, p 1 * x 1, (p 0 + p 1) * x 2] := by
    funext i
    fin_cases i <;> simp [member, A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [h]
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1, by simpa using congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [h0, h1, h2]

lemma eA (x : Fin 3 → ℂ) : dotProduct x (A.mulVec x) = x 0 * x 0 + x 2 * x 2 := by
  simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_three]

lemma eB (x : Fin 3 → ℂ) : dotProduct x (B.mulVec x) = x 1 * x 1 + x 2 * x 2 := by
  simp [B, dotProduct, Matrix.mulVec, Fin.sum_univ_three]

lemma p_ne (p : Fin 2 → ℂ) (hp : p ≠ 0) : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (funext fun i => by fin_cases i <;> simp [h.1, h.2])

lemma x_eq (x : Fin 3 → ℂ) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) : x = 0 :=
  funext fun i => by fin_cases i <;> simp [h0, h1, h2]

lemma ne01 : (![0, 1] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 1
lemma ne10 : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0
lemma ne1m : (![1, -1] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0

noncomputable abbrev q1 : Parameter := Projectivization.mk ℂ _ ne01
noncomputable abbrev q2 : Parameter := Projectivization.mk ℂ _ ne10
noncomputable abbrev q3 : Parameter := Projectivization.mk ℂ _ ne1m

lemma sing_eq : singularParameters A B = {q1, q2, q3} := by
  ext q
  simp only [singularParameters, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, rfl, x, hx, hker⟩
    rw [ker_iff] at hker
    obtain ⟨h0, h1, h2⟩ := hker
    by_cases hx0 : x 0 = 0
    · by_cases hx1 : x 1 = 0
      · have hx2 : x 2 ≠ 0 := fun h => hx (x_eq x hx0 hx1 h)
        have h : p 0 + p 1 = 0 := (mul_eq_zero.1 h2).resolve_right hx2
        right; right
        rw [Projectivization.mk_eq_mk_iff']
        exact ⟨p 0, funext fun i => by fin_cases i <;> simp <;> linear_combination -h⟩
      · have h : p 1 = 0 := (mul_eq_zero.1 h1).resolve_right hx1
        right; left
        rw [Projectivization.mk_eq_mk_iff']
        exact ⟨p 0, funext fun i => by fin_cases i <;> simp [h]⟩
    · have h : p 0 = 0 := (mul_eq_zero.1 h0).resolve_right hx0
      left
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨p 1, funext fun i => by fin_cases i <;> simp [h]⟩
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, ne01, rfl, ![1, 0, 0], fun h => by simpa using congrFun h 0,
        by rw [ker_iff]; simp⟩
    · exact ⟨_, ne10, rfl, ![0, 1, 0], fun h => by simpa using congrFun h 1,
        by rw [ker_iff]; simp⟩
    · exact ⟨_, ne1m, rfl, ![0, 0, 1], fun h => by simpa using congrFun h 2,
        by rw [ker_iff]; simp⟩

lemma lef : IsLefschetz A B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Matrix.IsSymm; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · unfold Matrix.IsSymm; ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  · intro p hp h
    have := (ker_iff p ![1, 1, 1]).1 (by rw [h]; exact Matrix.zero_mulVec _)
    obtain ⟨h0, h1, -⟩ := this
    simp at h0 h1
    rcases p_ne p hp with h | h
    · exact h h0
    · exact h h1
  · intro x hx hA hB p hp hker
    rw [ker_iff] at hker
    obtain ⟨h0, h1, h2⟩ := hker
    rw [eA] at hA
    rw [eB] at hB
    apply hx
    by_cases hp0 : p 0 = 0
    · have hp1 : p 1 ≠ 0 := (p_ne p hp).resolve_left (not_not.2 hp0)
      rw [hp0, zero_add] at h2
      have hx1 := (mul_eq_zero.1 h1).resolve_left hp1
      have hx2 := (mul_eq_zero.1 h2).resolve_left hp1
      rw [hx2, mul_zero, add_zero] at hA
      exact x_eq x (mul_self_eq_zero.1 hA) hx1 hx2
    · have hx0 := (mul_eq_zero.1 h0).resolve_left hp0
      by_cases hp1 : p 1 = 0
      · rw [hp1, add_zero] at h2
        have hx2 := (mul_eq_zero.1 h2).resolve_left hp0
        rw [hx2, mul_zero, add_zero] at hB
        exact x_eq x hx0 (mul_self_eq_zero.1 hB) hx2
      · have hx1 := (mul_eq_zero.1 h1).resolve_left hp1
        rw [hx0, mul_zero, zero_add] at hA
        exact x_eq x hx0 hx1 (mul_self_eq_zero.1 hA)
  · rintro p hp ⟨x, hx, hk⟩
    rw [ker_iff] at hk
    obtain ⟨k0, k1, k2⟩ := hk
    by_cases hp0 : p 0 = 0
    · have hp1 : p 1 ≠ 0 := (p_ne p hp).resolve_left (not_not.2 hp0)
      refine ⟨![1, 0, 0], fun h => by simpa using congrFun h 0, fun y => ?_⟩
      rw [ker_iff, hp0, zero_add]
      constructor
      · rintro ⟨-, y1, y2⟩
        refine ⟨y 0, funext fun i => ?_⟩
        fin_cases i <;> simp [(mul_eq_zero.1 y1).resolve_left hp1, (mul_eq_zero.1 y2).resolve_left hp1]
      · rintro ⟨c, rfl⟩
        simp
    · have hx0 := (mul_eq_zero.1 k0).resolve_left hp0
      by_cases hp1 : p 1 = 0
      · refine ⟨![0, 1, 0], fun h => by simpa using congrFun h 1, fun y => ?_⟩
        rw [ker_iff, hp1, add_zero]
        constructor
        · rintro ⟨y0, -, y2⟩
          refine ⟨y 1, funext fun i => ?_⟩
          fin_cases i <;> simp [(mul_eq_zero.1 y0).resolve_left hp0, (mul_eq_zero.1 y2).resolve_left hp0]
        · rintro ⟨c, rfl⟩
          simp
      · have hx1 := (mul_eq_zero.1 k1).resolve_left hp1
        have hx2 : x 2 ≠ 0 := fun h => hx (x_eq x hx0 hx1 h)
        have hs : p 0 + p 1 = 0 := (mul_eq_zero.1 k2).resolve_right hx2
        refine ⟨![0, 0, 1], fun h => by simpa using congrFun h 2, fun y => ?_⟩
        rw [ker_iff, hs]
        constructor
        · rintro ⟨y0, y1, -⟩
          refine ⟨y 2, funext fun i => ?_⟩
          fin_cases i <;> simp [(mul_eq_zero.1 y0).resolve_left hp0, (mul_eq_zero.1 y1).resolve_left hp1]
        · rintro ⟨c, rfl⟩
          simp
  · rw [sing_eq]; exact Set.toFinite _

lemma d12 : q1 ≠ q2 := by
  intro h
  rw [Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have := congrFun ha 1
  simp at this

lemma d13 : q1 ≠ q3 := by
  intro h
  rw [Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp at h0 h1
  rw [h0] at h1
  simp at h1

lemma d23 : q2 ≠ q3 := by
  intro h
  rw [Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp at h0 h1
  rw [h0] at h1
  simp at h1

end OMA.P_mo_406669

open OMA.P_mo_406669 in
/-- The pencil diag(s, t, s+t) is Lefschetz with exactly three singular members, an odd count. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406669.main) := by
  intro H
  have h := H A B lef
  rw [sing_eq, Set.ncard_eq_three.mpr ⟨_, _, _, d12, d13, d23, rfl⟩] at h
  revert h
  decide
