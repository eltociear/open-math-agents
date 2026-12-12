import OMAStatements.S_mo_308001
open Matrix

lemma OMA.S_mo_308001.r3 {m : ℕ} (W X Y Z : Matrix (Fin m) (Fin m) ℂ) :
    trace (W * X * Y * Z) = trace (Z * W * X * Y) := by
  rw [Matrix.trace_mul_comm]; simp only [mul_assoc]

lemma OMA.S_mo_308001.r1 {m : ℕ} (W X Y Z : Matrix (Fin m) (Fin m) ℂ) :
    trace (W * X * Y * Z) = trace (X * Y * Z * W) := (OMA.S_mo_308001.r3 X Y Z W).symm

lemma OMA.S_mo_308001.r2 {m : ℕ} (W X Y Z : Matrix (Fin m) (Fin m) ℂ) :
    trace (W * X * Y * Z) = trace (Y * Z * W * X) :=
  (OMA.S_mo_308001.r1 W X Y Z).trans (OMA.S_mo_308001.r1 X Y Z W)

lemma OMA.S_mo_308001.key4 {m : ℕ} (A B C E : Matrix (Fin m) (Fin m) ℂ) :
    trace ((A * C + C * A) * (B * E + E * B)) - trace ((B * C + C * B) * (A * E + E * A)) +
      trace ((A * B - B * A) * (C * E - E * C)) = 0 := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.trace_add, Matrix.trace_sub, ← mul_assoc]
  open OMA.S_mo_308001 in
  linear_combination r1 C A B E + r1 C A E B - r2 B C A E - r3 B C E A - r2 C B A E
    - r3 C B E A - r1 B A C E + r1 B A E C

theorem OMA.solution : type_of% @OMA.S_mo_308001.main := by
  intro N hN T d f _hH htr horth hd hf
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have L1 : ∀ (x : Fin (N ^ 2 - 1) → ℂ) e, trace ((∑ c, x c • T c) * T e) = x e / 2 := by
    intro x e
    rw [Finset.sum_mul, Matrix.trace_sum]
    simp_rw [smul_mul_assoc, Matrix.trace_smul, horth, smul_eq_mul, mul_ite, mul_zero]
    simp [Finset.sum_ite_eq']
    ring
  have L0 : ∀ (x : Fin (N ^ 2 - 1) → ℂ), trace (∑ c, x c • T c) = 0 := by
    intro x
    rw [Matrix.trace_sum]
    simp [Matrix.trace_smul, htr]
  have L2 : ∀ (x y : Fin (N ^ 2 - 1) → ℂ),
      trace ((∑ c, x c • T c) * (∑ c, y c • T c)) = ∑ c, x c * y c / 2 := by
    intro x y
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_mul_assoc, Matrix.trace_smul, Matrix.trace_mul_comm, L1 y c, smul_eq_mul]
    ring
  have P1 : ∀ a b c, d a b c = 2 * trace ((T a * T b + T b * T a) * T c) := by
    intro a b c
    rw [hd a b, add_mul, Matrix.trace_add, smul_mul_assoc, one_mul, Matrix.trace_smul, htr,
      smul_zero, zero_add, L1]
    ring
  have P2 : ∀ a b c, d a b c = d c a b ∧ d a b c = d b a c := by
    intro a b c
    refine ⟨?_, ?_⟩
    · rw [P1 a b c, P1 c a b]
      simp only [add_mul, Matrix.trace_add]
      rw [Matrix.trace_mul_cycle (T a) (T b) (T c), Matrix.trace_mul_cycle (T a) (T c) (T b)]
    · rw [P1 a b c, P1 b a c, add_comm (T a * T b)]
  have P3 : ∀ b c g h, ∑ a, d a b c * d a g h =
      2 * Matrix.trace ((T b * T c + T c * T b) * (T g * T h + T h * T g))
        - (2 / (N : ℂ)) * (if b = c then 1 else 0) * (if g = h then 1 else 0) := by
    intro b c g h
    have e : ∀ a, d a b c * d a g h = d b c a * d g h a := fun a => by
      rw [(P2 b c a).1, (P2 g h a).1]
    simp_rw [e]
    rw [hd b c, hd g h]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      Matrix.trace_add, Matrix.trace_smul, L0, L2, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    rw [Finset.mul_sum]
    split_ifs <;> field_simp <;> ring
  refine ⟨P1, P2, P3, ?_⟩
  intro a b c e
  have hF : ∑ g, f a b g * f c e g =
      -2 * trace ((T a * T b - T b * T a) * (T c * T e - T e * T c)) := by
    rw [hf a b, hf c e, smul_mul_smul_comm, Matrix.trace_smul, L2, Complex.I_mul_I,
      smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  have hA1 : ∑ g, d a c g * d b e g =
      2 * trace ((T a * T c + T c * T a) * (T b * T e + T e * T b))
        - (2 / (N : ℂ)) * (if a = c then 1 else 0) * (if b = e then 1 else 0) := by
    rw [← P3 a c b e]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [(P2 a c g).1, (P2 b e g).1]
  have hA2 : ∑ g, d b c g * d a e g =
      2 * trace ((T b * T c + T c * T b) * (T a * T e + T e * T a))
        - (2 / (N : ℂ)) * (if b = c then 1 else 0) * (if a = e then 1 else 0) := by
    rw [← P3 b c a e]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [(P2 b c g).1, (P2 a e g).1]
  rw [Finset.sum_sub_distrib]
  linear_combination hF - hA1 + hA2 - 2 * OMA.S_mo_308001.key4 (T a) (T b) (T c) (T e)
