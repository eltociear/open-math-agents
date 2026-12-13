import OMAStatements.S_mo_188119
import Mathlib

namespace OMA.P_mo_188119

lemma abs_main {K : Type*} [AddCommGroup K] (B : K → K → ℝ) (T : K → K)
    (hl : ∀ x y z, B (x - y) z = B x z - B y z)
    (hr : ∀ x y z, B x (y - z) = B x y - B x z)
    (hs : ∀ x y, B (T x) y = B x (T y))
    (hT : ∀ x y, T (x - y) = T x - T y)
    (hp : ∀ h, 0 ≤ B h h + B h (T h))
    (hnn : ∀ h, 0 ≤ B h h)
    (u : K) (n : ℕ) :
    B u u - B u (T^[n] u) ≤ n * (B u u - B u (T u)) := by
  have hsi : ∀ (a : ℕ) (x y : K), B (T^[a] x) y = B x (T^[a] y) := by
    intro a
    induction a with
    | zero => intro x y; rfl
    | succ a ih =>
      intro x y
      rw [Function.iterate_succ_apply' T a x, Function.iterate_succ_apply T a y, hs, ih]
  have hphi : ∀ w, B (T w) (T w - T (T w)) ≤ B w (w - T w) := by
    intro w
    have h1 := hp (w - T w)
    rw [hT] at h1
    simp only [hl, hr] at h1
    have e1 := hs w w
    have e2 := hs w (T w)
    simp only [hr]
    linarith
  have hA : ∀ j, B (T^[j] u) (T^[j] u - T (T^[j] u)) ≤ B u (u - T u) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (hphi _).trans ih
  have hodd : ∀ w, B w (T w) - B (T w) (T w) ≤ B w (w - T w) := by
    intro w
    have h1 := hnn (w - T w)
    simp only [hl, hr] at h1 ⊢
    have e1 := hs w w
    linarith
  have hd : ∀ k, B u (T^[k] u) - B u (T^[k + 1] u) ≤ B u (u - T u) := by
    intro k
    have e0 : ∀ j, B u (T^[2 * j + 1] u) = B (T^[j] u) (T (T^[j] u)) := by
      intro j
      rw [show 2 * j + 1 = j + (j + 1) by ring, Function.iterate_add_apply,
        Function.iterate_succ_apply']
      exact (hsi j u _).symm
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · have e1 : B u (T^[2 * j] u) = B (T^[j] u) (T^[j] u) := by
        rw [two_mul, Function.iterate_add_apply]
        exact (hsi j u _).symm
      have h2 := hA j
      rw [hr] at h2
      rw [e1, e0]
      exact h2
    · have e2 : B u (T^[2 * j + 1 + 1] u) = B (T (T^[j] u)) (T (T^[j] u)) := by
        rw [show 2 * j + 1 + 1 = (j + 1) + (j + 1) by ring, Function.iterate_add_apply,
          ← hsi (j + 1) u, Function.iterate_succ_apply']
      rw [e0, e2]
      exact (hodd _).trans (hA j)
  have ht : ∀ n : ℕ, B u u - B u (T^[n] u) ≤ n * B u (u - T u) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hd n
      push_cast
      linarith
  have h3 := ht n
  rw [hr] at h3
  exact h3

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}

/-- The summed inner product on `Fin m → H`. -/
noncomputable def Bf (g h : Fin m → H) : ℝ := ∑ i, inner ℝ (g i) (h i)

/-- The action of a real matrix on `Fin m → H`. -/
def Tf (P : Matrix (Fin m) (Fin m) ℝ) (g : Fin m → H) : Fin m → H :=
  fun i => ∑ j, P i j • g j

lemma Bf_T (P : Matrix (Fin m) (Fin m) ℝ) (g h : Fin m → H) :
    Bf g (Tf P h) = ∑ i, ∑ j, P i j * inner ℝ (g i) (h j) := by
  unfold Bf Tf
  simp only [inner_sum, real_inner_smul_right]

lemma Bf_T' (P : Matrix (Fin m) (Fin m) ℝ) (g h : Fin m → H) :
    Bf (Tf P g) h = ∑ i, ∑ j, P i j * inner ℝ (g j) (h i) := by
  unfold Bf Tf
  simp only [sum_inner, real_inner_smul_left]

lemma ident_sub (Q : Matrix (Fin m) (Fin m) ℝ) (hQs : ∀ i j, Q j i = Q i j)
    (hQ1 : ∀ i, ∑ j, Q i j = 1) (g : Fin m → H) :
    ∑ i, ∑ j, Q i j * ‖g i - g j‖ ^ 2 = 2 * Bf g g - 2 * Bf g (Tf Q g) := by
  have hc1 : ∀ j, ∑ i, Q i j = 1 := fun j =>
    (Finset.sum_congr rfl fun i _ => hQs j i).trans (hQ1 j)
  have e1 : ∑ i, ∑ j, Q i j * ‖g i‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hQ1, one_mul]
  have e2 : ∑ i, ∑ j, Q i j * ‖g j‖ ^ 2 = ∑ j, ‖g j‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hc1, one_mul]
  have e3 : Bf g g = ∑ i, ‖g i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _
  rw [Bf_T, e3]
  have e4 : ∀ i j, Q i j * ‖g i - g j‖ ^ 2 =
      Q i j * ‖g i‖ ^ 2 - 2 * (Q i j * inner ℝ (g i) (g j)) + Q i j * ‖g j‖ ^ 2 := fun i j => by
    rw [norm_sub_sq_real]; ring
  simp only [e4, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [e1, e2]
  ring

lemma ident_add (Q : Matrix (Fin m) (Fin m) ℝ) (hQs : ∀ i j, Q j i = Q i j)
    (hQ1 : ∀ i, ∑ j, Q i j = 1) (g : Fin m → H) :
    ∑ i, ∑ j, Q i j * ‖g i + g j‖ ^ 2 = 2 * Bf g g + 2 * Bf g (Tf Q g) := by
  have hc1 : ∀ j, ∑ i, Q i j = 1 := fun j =>
    (Finset.sum_congr rfl fun i _ => hQs j i).trans (hQ1 j)
  have e1 : ∑ i, ∑ j, Q i j * ‖g i‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hQ1, one_mul]
  have e2 : ∑ i, ∑ j, Q i j * ‖g j‖ ^ 2 = ∑ j, ‖g j‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hc1, one_mul]
  have e3 : Bf g g = ∑ i, ‖g i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _
  rw [Bf_T, e3]
  have e4 : ∀ i j, Q i j * ‖g i + g j‖ ^ 2 =
      Q i j * ‖g i‖ ^ 2 + 2 * (Q i j * inner ℝ (g i) (g j)) + Q i j * ‖g j‖ ^ 2 := fun i j => by
    rw [norm_add_sq_real]; ring
  simp only [e4, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e1, e2]
  ring

lemma pow_row (P : Matrix (Fin m) (Fin m) ℝ) (hP1 : ∀ i, ∑ j, P i j = 1) (n : ℕ) :
    ∀ i, ∑ j, (P ^ n) i j = 1 := by
  induction n with
  | zero => intro i; simp [Matrix.one_apply]
  | succ n ih =>
    intro i
    rw [pow_succ']
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih, mul_one]
    exact hP1 i

lemma iter_T (P : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) (g : Fin m → H) :
    (Tf P)^[n] g = Tf (P ^ n) g := by
  induction n with
  | zero =>
    funext i
    simp [Tf, Matrix.one_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    funext i
    simp only [Tf, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]

end OMA.P_mo_188119

open OMA.P_mo_188119 in
/-- Rewrite both sides as 2(⟨f,f⟩ − ⟨f,Pⁿf⟩); for the self-adjoint operator P with I + P ≥ 0 each increment ⟨f,Pᵏf⟩ − ⟨f,Pᵏ⁺¹f⟩ is at most ⟨f,(I−P)f⟩, then telescope. -/
theorem OMA.solution : type_of% @OMA.S_mo_188119.main := by
  intro H _ _ m P hPt hnn h1 f n
  have hsym : ∀ i j, P j i = P i j := fun i j => congrFun (congrFun hPt i) j
  have hpt : (P ^ n).transpose = P ^ n := by rw [Matrix.transpose_pow, hPt]
  have hsymn : ∀ i j, (P ^ n) j i = (P ^ n) i j := fun i j => congrFun (congrFun hpt i) j
  have key := abs_main (K := Fin m → H) Bf (Tf P)
    (fun x y z => by
      unfold Bf
      simp only [Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib])
    (fun x y z => by
      unfold Bf
      simp only [Pi.sub_apply, inner_sub_right, Finset.sum_sub_distrib])
    (fun x y => by
      rw [Bf_T', Bf_T, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym])
    (fun x y => by
      funext i
      simp only [Tf, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib])
    (fun h => by
      have e := ident_add P hsym h1 h
      have : 0 ≤ ∑ i, ∑ j, P i j * ‖h i + h j‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (hnn i j) (sq_nonneg _)
      linarith)
    (fun h => Finset.sum_nonneg fun i _ => real_inner_self_nonneg)
    f n
  rw [iter_T] at key
  rw [ident_sub (P ^ n) hsymn (pow_row P h1 n) f, ident_sub P hsym h1 f]
  linarith
