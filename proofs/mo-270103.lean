import OMAStatements.S_mo_270103
import Mathlib

namespace OMA.P_mo_270103
open OMA.S_mo_270103

theorem sub_eq_zero' (z w : ℚ × ℚ) : qiSub z w = (0, 0) ↔ z = w := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [qiSub] at h1 h2
    exact Prod.ext (by linarith) (by linarith)
  · rintro rfl
    simp [qiSub]

theorem mul_sub' (z w v : ℚ × ℚ) : qiMul z (qiSub w v) = qiSub (qiMul z w) (qiMul z v) :=
  Prod.ext (by simp only [qiMul, qiSub]; ring) (by simp only [qiMul, qiSub]; ring)

theorem mul_left_comm' (z w v : ℚ × ℚ) : qiMul z (qiMul w v) = qiMul w (qiMul z v) :=
  Prod.ext (by simp only [qiMul]; ring) (by simp only [qiMul]; ring)

theorem mul_zero' (z : ℚ × ℚ) : qiMul z (0, 0) = (0, 0) := by simp [qiMul]

theorem zero_mul' (z : ℚ × ℚ) : qiMul (0, 0) z = (0, 0) := by simp [qiMul]

theorem norm_ne (a : ℚ × ℚ) (ha : a ≠ (0, 0)) : a.1 * a.1 + a.2 * a.2 ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := mul_self_add_mul_self_eq_zero.mp h
  exact ha (Prod.ext h1 h2)

theorem inj (a : ℚ × ℚ) (ha : a ≠ (0, 0)) (x : ℚ × ℚ) (h : qiMul a x = (0, 0)) : x = (0, 0) := by
  have hN := norm_ne a ha
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [qiMul] at h1 h2
  have e1 : (a.1 * a.1 + a.2 * a.2) * x.1 = 0 := by linear_combination a.1 * h1 + a.2 * h2
  have e2 : (a.1 * a.1 + a.2 * a.2) * x.2 = 0 := by linear_combination a.1 * h2 - a.2 * h1
  exact Prod.ext ((mul_eq_zero.mp e1).resolve_left hN) ((mul_eq_zero.mp e2).resolve_left hN)

theorem cancel (a : ℚ × ℚ) (ha : a ≠ (0, 0)) (x y : ℚ × ℚ) (h : qiMul a x = qiMul a y) : x = y := by
  apply (sub_eq_zero' x y).1
  apply inj a ha
  rw [mul_sub', h]
  exact (sub_eq_zero' _ _).2 rfl

theorem surj (a : ℚ × ℚ) (ha : a ≠ (0, 0)) (y : ℚ × ℚ) : ∃ x, qiMul a x = y := by
  have hN : a.1 ^ 2 + a.2 ^ 2 ≠ 0 := by
    rw [pow_two, pow_two]
    exact norm_ne a ha
  refine ⟨((a.1 * y.1 + a.2 * y.2) / (a.1 ^ 2 + a.2 ^ 2),
    (a.1 * y.2 - a.2 * y.1) / (a.1 ^ 2 + a.2 ^ 2)), ?_⟩
  refine Prod.ext ?_ ?_
  · simp only [qiMul]
    field_simp
    ring
  · simp only [qiMul]
    field_simp
    ring

theorem eig0 : dbarEig (0, 0) 0 0 = (0, 0) := by simp [dbarEig]

theorem eig_ne (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) : dbarEig (0, 0) m n ≠ (0, 0) := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [dbarEig, add_zero] at h1 h2
  have e1 : m = 0 := by exact_mod_cast h1
  have e2 : n = 0 := by
    have : (n : ℚ) = 0 := by linarith
    exact_mod_cast this
  rcases hmn with h | h
  · exact h e1
  · exact h e2

theorem part1 (lam1 lam2 : ℚ × ℚ) (hlam : lam1 ≠ (1, 0)) :
    (∀ x, locD1 lam1 lam2 (locD0 lam1 lam2 x) = (0, 0)) ∧
    (∀ x, locD0 lam1 lam2 x = ((0, 0), (0, 0)) → x = (0, 0)) ∧
    (∀ ab, locD1 lam1 lam2 ab = (0, 0) ↔ ∃ x, locD0 lam1 lam2 x = ab) ∧
    (∀ z, ∃ ab, locD1 lam1 lam2 ab = z) := by
  have ha : qiSub lam1 (1, 0) ≠ (0, 0) := fun h => hlam ((sub_eq_zero' _ _).1 h)
  have h1 : ∀ x, locD1 lam1 lam2 (locD0 lam1 lam2 x) = (0, 0) := by
    intro x
    exact Prod.ext (by simp only [locD1, locD0, qiMul, qiSub]; ring)
      (by simp only [locD1, locD0, qiMul, qiSub]; ring)
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro x hx
    exact inj _ ha x (congrArg Prod.fst hx)
  · intro ab
    constructor
    · intro h
      obtain ⟨x, hx⟩ := surj _ ha ab.1
      refine ⟨x, Prod.ext hx ?_⟩
      show qiMul (qiSub lam2 (1, 0)) x = ab.2
      have hab : qiMul (qiSub lam1 (1, 0)) ab.2 = qiMul (qiSub lam2 (1, 0)) ab.1 :=
        (sub_eq_zero' _ _).1 h
      apply cancel _ ha
      rw [mul_left_comm', hx, hab]
    · rintro ⟨x, rfl⟩
      exact h1 x
  · intro z
    obtain ⟨y, hy⟩ := surj _ ha z
    refine ⟨((0, 0), y), ?_⟩
    show qiSub (qiMul (qiSub lam1 (1, 0)) y) (qiMul (qiSub lam2 (1, 0)) (0, 0)) = z
    rw [hy, mul_zero']
    simp [qiSub]

end OMA.P_mo_270103

open OMA.S_mo_270103 OMA.P_mo_270103

/-- Nonzero Gaussian rationals are invertible (norm is a nonzero sum of squares), so the degree-0
differential is injective and the complex is exact; the diagonal Dolbeault operator is inverted
mode by mode, with the single zero eigenvalue at `t = 0` giving the 1-dimensional kernel/cokernel. -/
theorem OMA.solution : type_of% @OMA.S_mo_270103.main := by
  refine ⟨part1, ?_, ?_, ?_, ?_⟩
  · intro t hpos hlt
    have hne : ∀ m n : ℤ, dbarEig t m n ≠ (0, 0) := by
      intro m n h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [dbarEig] at h1 h2
      have e1 : t.1 = -(m : ℚ) := by linarith
      have e2 : t.2 = (n : ℚ) := by linarith
      rw [e1, e2] at hpos hlt
      have hp : (0 : ℚ) < ((m * m + n * n : ℤ) : ℚ) := by push_cast; nlinarith
      have hl : ((m * m + n * n : ℤ) : ℚ) < 1 := by push_cast; nlinarith
      have hp' : (0 : ℤ) < m * m + n * n := by exact_mod_cast hp
      have hl' : m * m + n * n < (1 : ℤ) := by exact_mod_cast hl
      linarith
    refine ⟨hne, ?_, ?_, ?_⟩
    · intro f₁ f₂ h
      funext mn
      exact cancel _ (hne mn.1 mn.2) _ _ (congrFun h mn)
    · intro g
      choose f hf using fun mn : ℤ × ℤ => surj (dbarEig t mn.1 mn.2) (hne mn.1 mn.2) (g mn)
      exact ⟨f, funext hf⟩
    · intro f h
      funext mn
      exact inj _ (hne mn.1 mn.2) _ (congrFun h mn)
  · refine ⟨eig0, eig_ne, ?_, ?_, ?_⟩
    · intro f
      constructor
      · intro h m n hmn
        exact inj _ (eig_ne m n hmn) _ (congrFun h (m, n))
      · intro h
        funext mn
        obtain ⟨m, n⟩ := mn
        show qiMul (dbarEig (0, 0) m n) (f (m, n)) = (0, 0)
        by_cases hmn : m ≠ 0 ∨ n ≠ 0
        · rw [h m n hmn, mul_zero']
        · rw [not_or, not_not, not_not] at hmn
          obtain ⟨rfl, rfl⟩ := hmn
          rw [eig0, zero_mul']
    · intro g
      constructor
      · rintro ⟨f, rfl⟩
        show qiMul (dbarEig (0, 0) 0 0) (f (0, 0)) = (0, 0)
        rw [eig0, zero_mul']
      · intro hg
        have key : ∀ mn : ℤ × ℤ, ∃ x, qiMul (dbarEig (0, 0) mn.1 mn.2) x = g mn := by
          intro mn
          obtain ⟨m, n⟩ := mn
          show ∃ x, qiMul (dbarEig (0, 0) m n) x = g (m, n)
          by_cases hmn : m ≠ 0 ∨ n ≠ 0
          · exact surj _ (eig_ne m n hmn) _
          · rw [not_or, not_not, not_not] at hmn
            obtain ⟨rfl, rfl⟩ := hmn
            exact ⟨(0, 0), by rw [hg, mul_zero']⟩
        choose f hf using key
        exact ⟨f, funext hf⟩
    · refine ⟨fun mn => if mn = (0, 0) then (1, 0) else (0, 0), ?_, ?_⟩
      · intro h
        have h1 := congrFun h (0, 0)
        simp at h1
      · funext mn
        obtain ⟨m, n⟩ := mn
        show qiMul (dbarEig (0, 0) m n) (if (m, n) = ((0, 0) : ℤ × ℤ) then (1, 0) else (0, 0)) = (0, 0)
        by_cases h : (m, n) = ((0, 0) : ℤ × ℤ)
        · rw [if_pos h]
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rw [eig0, zero_mul']
        · rw [if_neg h, mul_zero']
  · constructor
    · simp [delEig0]
    · simp [delEig0]
  · intro lam2
    have hne : ((-1, 0) : ℚ × ℚ) ≠ (1, 0) := by
      intro h
      have := congrArg Prod.fst h
      norm_num at this
    refine ⟨fun ab h => ((part1 (-1, 0) lam2 hne).2.2.1 ab).1 h, fun _ => (1, 0), ?_⟩
    intro f h
    have h1 : qiMul (dbarEig (0, 0) 0 0) (f (0, 0)) = (1, 0) := congrFun h (0, 0)
    rw [eig0, zero_mul'] at h1
    simp at h1
