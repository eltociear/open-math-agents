import OMAStatements.S_mo_416906
import Mathlib

namespace Pre0Mo416906
open OMA.S_mo_416906 Polynomial

theorem coeL (l : List ℕ) :
    ((do let a ← l; pure (a:ℚ)) : List ℚ) = List.map (fun a : ℕ => (a:ℚ)) l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp at ih ⊢
    exact ih

theorem vcons (a : ℕ) (bs : List ℕ) : vandermonde (a :: bs) =
    (List.map (fun b : ℕ => (a : ℚ) - (b:ℚ)) bs).prod * vandermonde bs := by
  rw [vandermonde, coeL, List.map_map]; rfl

theorem fpf (μ : List ℕ) : fixedPointFormula μ = C (dimension μ / (μ.sum.factorial : ℚ)) *
    descPochhammer ℚ (μ.sum - μ.length) *
    (List.map (fun a : ℕ => (X : ℚ[X]) - C (((μ.sum - μ.length : ℕ) : ℚ) + (a : ℚ)))
      (shifted μ)).prod := by
  rw [fixedPointFormula, coeL, List.map_map]; rfl

def P (n : ℕ) (μ : List ℕ) : ℚ :=
  ((shifted μ).map (fun b : ℕ => ((n + μ.length : ℕ) : ℚ) - (b : ℚ))).prod

def F (μ : List ℕ) : ℚ := ((shifted μ).map (fun a => (a.factorial : ℚ))).prod

theorem F_pos (μ : List ℕ) : 0 < F μ := by
  unfold F
  apply List.prod_pos
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  exact_mod_cast Nat.factorial_pos a

theorem len_le_sum (μ : List ℕ) (h : ∀ a ∈ μ, 0 < a) : μ.length ≤ μ.sum := by
  induction μ with
  | nil => simp
  | cons a t ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem shifted_le (μ : List ℕ) (n : ℕ) (h : ∀ a ∈ μ, a ≤ n) :
    ∀ b ∈ shifted μ, b ≤ n + μ.length := by
  induction μ with
  | nil => simp [shifted]
  | cons a t ih =>
    intro b hb
    simp only [shifted, List.mem_cons] at hb
    have h1 := h a (by simp)
    simp only [List.length_cons]
    rcases hb with rfl | hb
    · omega
    · have := ih (fun c hc => h c (by simp [hc])) b hb
      omega

theorem vand_nonneg (μ : List ℕ) (h : μ.Pairwise (fun a b => b ≤ a)) :
    0 ≤ vandermonde (shifted μ) := by
  induction μ with
  | nil => simp [shifted, vandermonde]
  | cons a t ih =>
    rw [List.pairwise_cons] at h
    simp only [shifted]
    rw [vcons]
    apply mul_nonneg _ (ih h.2)
    apply List.prod_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    have := shifted_le t a h.1 b hb
    have h2 : (b : ℚ) ≤ ((a + t.length : ℕ) : ℚ) := by exact_mod_cast this
    linarith

theorem dim_nonneg (μ : List ℕ) (h : μ.Pairwise (fun a b => b ≤ a)) : 0 ≤ dimension μ := by
  unfold dimension
  apply div_nonneg
  · exact mul_nonneg (by positivity) (vand_nonneg μ h)
  · exact (F_pos μ).le

theorem P_bounds (μ : List ℕ) : ∀ n : ℕ, (∀ a ∈ μ, a ≤ n) →
    0 ≤ P n μ ∧ P n μ ≤ ((n + μ.length).descFactorial μ.length : ℚ) := by
  induction μ with
  | nil => intro n _; simp [P, shifted]
  | cons a t ih =>
    intro n h
    have h1 := h a (by simp)
    obtain ⟨i1, i2⟩ := ih (n + 1) (fun c hc => Nat.le_succ_of_le (h c (by simp [hc])))
    have e : P n (a :: t) = ((n : ℚ) + 1 - a) * P (n + 1) t := by
      simp only [P, shifted, List.map_cons, List.prod_cons, List.length_cons]
      have e2 : n + (t.length + 1) = n + 1 + t.length := by omega
      rw [e2]
      congr 1
      push_cast
      ring
    have h1' : (a : ℚ) ≤ n := by exact_mod_cast h1
    have e3 : ((n + (a :: t).length).descFactorial (a :: t).length : ℚ)
        = ((n : ℚ) + 1) * ((n + 1 + t.length).descFactorial t.length : ℚ) := by
      have e2 : n + (a :: t).length = n + 1 + t.length := by simp; omega
      rw [e2, List.length_cons, Nat.descFactorial_succ]
      have : n + 1 + t.length - t.length = n + 1 := by omega
      rw [this]
      push_cast
      ring
    rw [e, e3]
    constructor
    · exact mul_nonneg (by linarith) i1
    · apply mul_le_mul (by linarith [show (0:ℚ) ≤ a from by positivity]) i2 i1 (by positivity)

theorem dim_cons (n : ℕ) (μ : List ℕ) :
    dimension (n :: μ) = ((n + μ.sum).factorial : ℚ) * (P n μ * vandermonde (shifted μ)) /
      (((n + μ.length).factorial : ℚ) * F μ) := by
  simp [dimension, shifted, vcons, P, F]

theorem dim_cons' (n : ℕ) (μ : List ℕ) (hl : μ.length ≤ μ.sum) :
    dimension (n :: μ) = ((n + μ.sum).descFactorial (μ.sum - μ.length) : ℚ) *
      P n μ * vandermonde (shifted μ) / F μ := by
  rw [dim_cons]
  have h := Nat.factorial_mul_descFactorial (show μ.sum - μ.length ≤ n + μ.sum by omega)
  have e : n + μ.sum - (μ.sum - μ.length) = n + μ.length := by omega
  rw [e] at h
  have hq : ((n + μ.sum).factorial : ℚ) = ((n + μ.length).factorial : ℚ) *
      ((n + μ.sum).descFactorial (μ.sum - μ.length) : ℚ) := by exact_mod_cast h.symm
  rw [hq]
  have h1 : ((n + μ.length).factorial : ℚ) ≠ 0 := by positivity
  have h2 := (F_pos μ).ne'
  field_simp

theorem eval_formula (n : ℕ) (μ : List ℕ) (hl : μ.length ≤ μ.sum) :
    (fixedPointFormula μ).eval ((n + μ.sum : ℕ) : ℚ) =
      dimension μ / (μ.sum.factorial : ℚ) *
        ((n + μ.sum).descFactorial (μ.sum - μ.length) : ℚ) * P n μ := by
  rw [fpf, eval_mul, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, eval_list_prod,
    List.map_map]
  congr 1
  unfold P
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp, eval_sub, eval_X, eval_C]
  push_cast [Nat.cast_sub hl]
  ring

theorem eval_formula' (n : ℕ) (μ : List ℕ) (hl : μ.length ≤ μ.sum) :
    (fixedPointFormula μ).eval ((n + μ.sum : ℕ) : ℚ) = dimension (n :: μ) := by
  rw [eval_formula n μ hl, dim_cons' n μ hl]
  unfold dimension
  have h1 : (μ.sum.factorial : ℚ) ≠ 0 := by positivity
  have h2 := (F_pos μ).ne'
  change _ = _ / F μ
  change (_ / F μ) / _ * _ * _ = _
  field_simp

theorem spec (μ : List ℕ) (hl : μ.length ≤ μ.sum) :
    IsFixedPointSpecialization μ (fixedPointFormula μ) := by
  intro m hm
  have := eval_formula' (m - μ.sum) μ hl
  have e : m - μ.sum + μ.sum = m := by omega
  rwa [e] at this

theorem bound (n : ℕ) (μ : List ℕ) (hl : μ.length ≤ μ.sum)
    (hp : μ.Pairwise (fun a b => b ≤ a)) (hn : ∀ a ∈ μ, a ≤ n) :
    |(fixedPointFormula μ).eval ((n + μ.sum : ℕ) : ℚ)| ≤
      ((n + μ.sum).choose μ.sum : ℚ) * dimension μ := by
  obtain ⟨p1, p2⟩ := P_bounds μ n hn
  have hd := dim_nonneg μ hp
  rw [eval_formula n μ hl]
  have hD : (0:ℚ) ≤ ((n + μ.sum).descFactorial (μ.sum - μ.length) : ℚ) := by positivity
  have hs : (0:ℚ) < (μ.sum.factorial : ℚ) := by positivity
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (div_nonneg hd hs.le) hD) p1)]
  -- descFactorial split
  have a1 := Nat.factorial_mul_descFactorial (show μ.sum - μ.length ≤ n + μ.sum by omega)
  have e : n + μ.sum - (μ.sum - μ.length) = n + μ.length := by omega
  rw [e] at a1
  have a2 := Nat.factorial_mul_descFactorial (show μ.length ≤ n + μ.length by omega)
  have e2 : n + μ.length - μ.length = n := by omega
  rw [e2] at a2
  have a3 := Nat.factorial_mul_descFactorial (show μ.sum ≤ n + μ.sum by omega)
  have e3 : n + μ.sum - μ.sum = n := by omega
  rw [e3] at a3
  have a4 := Nat.descFactorial_eq_factorial_mul_choose (n + μ.sum) μ.sum
  have key : (n + μ.sum).descFactorial (μ.sum - μ.length) * (n + μ.length).descFactorial μ.length
      = μ.sum.factorial * (n + μ.sum).choose μ.sum := by
    rw [← a4]
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos n)
    rw [a3, ← a1, ← a2]
    ring
  have keyq : ((n + μ.sum).descFactorial (μ.sum - μ.length) : ℚ) *
      ((n + μ.length).descFactorial μ.length : ℚ)
      = (μ.sum.factorial : ℚ) * ((n + μ.sum).choose μ.sum : ℚ) := by exact_mod_cast key
  have step : ((n + μ.sum).descFactorial (μ.sum - μ.length) : ℚ) * P n μ ≤
      (μ.sum.factorial : ℚ) * ((n + μ.sum).choose μ.sum : ℚ) := by
    rw [← keyq]
    exact mul_le_mul_of_nonneg_left p2 hD
  have hdd : 0 ≤ dimension μ / (μ.sum.factorial : ℚ) := div_nonneg hd hs.le
  calc dimension μ / (μ.sum.factorial : ℚ) *
        ((n + μ.sum).descFactorial (μ.sum - μ.length) : ℚ) * P n μ
      = dimension μ / (μ.sum.factorial : ℚ) *
        (((n + μ.sum).descFactorial (μ.sum - μ.length) : ℚ) * P n μ) := by ring
    _ ≤ dimension μ / (μ.sum.factorial : ℚ) *
        ((μ.sum.factorial : ℚ) * ((n + μ.sum).choose μ.sum : ℚ)) :=
        mul_le_mul_of_nonneg_left step hdd
    _ = ((n + μ.sum).choose μ.sum : ℚ) * dimension μ := by field_simp

theorem all_le (μ : List ℕ) (n : ℕ) (hp : μ.Pairwise (fun a b => b ≤ a))
    (h : μ.headD 0 ≤ n) : ∀ a ∈ μ, a ≤ n := by
  cases μ with
  | nil => simp
  | cons a t =>
    rw [List.pairwise_cons] at hp
    simp only [List.headD_cons] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h
    · exact (hp.1 b hb).trans h

theorem uniq (μ : List ℕ) (p : ℚ[X]) (hl : μ.length ≤ μ.sum)
    (h : IsFixedPointSpecialization μ p) : p = fixedPointFormula μ := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _
    ((Set.Ici_infinite (μ.sum + μ.headD 0)).image (Nat.cast_injective (R := ℚ)).injOn)
  rintro x ⟨m, hm, rfl⟩
  show eval (m : ℚ) p = eval (m : ℚ) (fixedPointFormula μ)
  rw [h m hm, spec μ hl m hm]

end Pre0Mo416906

theorem OMA.solution : type_of% @OMA.S_mo_416906.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ p hp hpos hspec
    have hl := Pre0Mo416906.len_le_sum μ hpos
    have hpe := Pre0Mo416906.uniq μ p hl hspec
    refine ⟨hpe, ?_⟩
    intro m hm
    have hb := Pre0Mo416906.bound (m - μ.sum) μ hl hp
      (Pre0Mo416906.all_le μ _ hp (by omega))
    have e : m - μ.sum + μ.sum = m := by omega
    rw [e] at hb
    rw [hpe]
    exact hb
  · exact Pre0Mo416906.spec [1, 1] (by simp)
  · simp [Pre0Mo416906.fpf, OMA.S_mo_416906.dimension,
      OMA.S_mo_416906.shifted, Pre0Mo416906.vcons, OMA.S_mo_416906.vandermonde]
    norm_num
  · simp [Nat.choose]
