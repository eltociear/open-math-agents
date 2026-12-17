import OMAStatements.S_mo_85469
import Mathlib

namespace OMA.P_mo_85469
open OMA.S_mo_85469

theorem dot_eq : ∀ {d : Nat} (u v : Fin d → Int), dot u v = ∑ i, u i * v i
  | 0, u, v => by simp [dot]
  | d + 1, u, v => by
      rw [dot, Fin.sum_univ_castSucc, dot_eq]
      rw [add_comm]
      rfl

theorem dot_neg_left {d : Nat} (u v : Fin d → Int) : dot (negVec u) v = - dot u v := by
  simp [dot_eq, negVec, Finset.sum_neg_distrib]

theorem dot_neg_right {d : Nat} (u v : Fin d → Int) : dot u (negVec v) = - dot u v := by
  simp [dot_eq, negVec, Finset.sum_neg_distrib]

theorem dot_smul_left {d : Nat} (k : Int) (u v : Fin d → Int) :
    dot (smulVec k u) v = k * dot u v := by
  simp [dot_eq, smulVec, Finset.mul_sum, mul_assoc]

theorem dot_add_left {d : Nat} (u w v : Fin d → Int) :
    dot (addVec u w) v = dot u v + dot w v := by
  simp [dot_eq, addVec, add_mul, Finset.sum_add_distrib]

theorem fl_le {α : Type} (f : α → Nat) :
    ∀ (l : List α) (a n : Nat),
      l.foldl (fun acc v => max acc (f v)) a ≤ n ↔ a ≤ n ∧ ∀ v ∈ l, f v ≤ n
  | [], a, n => by simp
  | x :: l, a, n => by
      simp only [List.foldl, fl_le f l, max_le_iff, List.mem_cons, forall_eq_or_imp]
      tauto

theorem fl_ge {α : Type} (f : α → Nat) (l : List α) (a : Nat) (v : α) (hv : v ∈ l) :
    f v ≤ l.foldl (fun acc v => max acc (f v)) a :=
  ((fl_le f l a _).1 le_rfl).2 v hv

theorem fl_mul {α : Type} (f : α → Nat) (c : Nat) :
    ∀ (l : List α) (a : Nat),
      l.foldl (fun acc v => max acc (c * f v)) (c * a) =
        c * l.foldl (fun acc v => max acc (f v)) a
  | [], a => rfl
  | x :: l, a => by
      simp only [List.foldl]
      rw [Nat.mul_max_mul_left, fl_mul f c l]

theorem tn_le {d : Nat} (V : List (Fin d → Int)) (u : Fin d → Int) (n : Nat) :
    thurstonNorm V u ≤ n ↔ ∀ v ∈ V, (dot u v).natAbs ≤ n := by
  unfold thurstonNorm
  rw [fl_le]
  simp

theorem tn_ge {d : Nat} (V : List (Fin d → Int)) (u v : Fin d → Int) (hv : v ∈ V) :
    (dot u v).natAbs ≤ thurstonNorm V u :=
  fl_ge (fun v => (dot u v).natAbs) V 0 v hv

theorem face_norm {d : Nat} (V : List (Fin d → Int)) (v : Fin d → Int)
    (hV : ∀ w ∈ V, negVec w ∈ V) (hv : v ∈ V) (u : Fin d → Int) (hu : FaceCone V v u) :
    0 ≤ dot u v ∧ (thurstonNorm V u : Int) = dot u v := by
  have h0 : 0 ≤ dot u v := by
    have := hu _ (hV v hv)
    rw [dot_neg_right] at this
    omega
  refine ⟨h0, ?_⟩
  have : thurstonNorm V u = (dot u v).natAbs := by
    apply le_antisymm
    · rw [tn_le]
      intro w hw
      have h1 := hu w hw
      have h2 := hu _ (hV w hw)
      rw [dot_neg_right] at h2
      omega
    · exact tn_ge V u v hv
  rw [this]
  omega

end OMA.P_mo_85469

open OMA.S_mo_85469 OMA.P_mo_85469 in
/-- Dot product is linear (it is a finite sum), the norm is a foldl-max characterised by an upper-bound lemma, face cones are where the norm equals the vertex pairing, and open cones are stable once m exceeds the norm of the perturbation. -/
theorem OMA.solution : type_of% @OMA.S_mo_85469.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g b
    unfold chiMinus
    omega
  · intro d V u w k
    refine ⟨?_, ?_, ?_⟩
    · unfold thurstonNorm
      simp [dot_neg_left]
    · unfold thurstonNorm
      have := fl_mul (fun v => (dot u v).natAbs) k.natAbs V 0
      simp only [mul_zero] at this
      rw [← this]
      simp [dot_smul_left, Int.natAbs_mul]
    · rw [tn_le]
      intro v hv
      have h1 := tn_ge V u v hv
      have h2 := tn_ge V w v hv
      rw [dot_add_left]
      omega
  · intro d V v hV hv
    refine ⟨face_norm V v hV hv, ?_, ?_⟩
    · intro u1 u2 h1 h2
      have hadd : FaceCone V v (addVec u1 u2) := by
        intro w hw
        rw [dot_add_left, dot_add_left]
        have := h1 w hw
        have := h2 w hw
        omega
      refine ⟨hadd, ?_⟩
      have e1 := (face_norm V v hV hv u1 h1).2
      have e2 := (face_norm V v hV hv u2 h2).2
      have e3 := (face_norm V v hV hv _ hadd).2
      rw [dot_add_left] at e3
      omega
    · intro k u hk hu w hw
      rw [dot_smul_left, dot_smul_left]
      exact mul_le_mul_of_nonneg_left (hu w hw) hk
  · intro d V v u w hu
    refine ⟨thurstonNorm V w + (dot w v).natAbs + 1, fun m hm w' hw' hne => ?_⟩
    rw [dot_add_left, dot_add_left, dot_smul_left, dot_smul_left]
    have h1 := hu w' hw' hne
    have h2 := tn_ge V w w' hw'
    have h3 : (m : Int) * (dot u w' + 1) ≤ (m : Int) * dot u v :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have h4 : ((thurstonNorm V w + (dot w v).natAbs + 1 : Nat) : Int) ≤ m := by exact_mod_cast hm
    push_cast at h4
    have h5 : (((dot w w').natAbs : Nat) : Int) ≤ thurstonNorm V w := by exact_mod_cast h2
    rw [Int.natCast_natAbs] at h5
    have h6 := le_abs_self (dot w w')
    have h7 := neg_abs_le (dot w v)
    have h8 : (m : Int) * dot u w' + m ≤ (m : Int) * dot u v := by linarith
    linarith
  · intro u
    have hd : ∀ a b : Int, dot u (vec2 a b) = u 0 * a + u 1 * b := by
      intro a b
      rw [dot_eq, Fin.sum_univ_two]
      rfl
    have n1 : vec2 1 (-1) ≠ vec2 1 1 := fun h => by
      have := congrFun h 1; simp [vec2] at this
    have n2 : vec2 (-1) 1 ≠ vec2 1 1 := fun h => by
      have := congrFun h 0; simp [vec2] at this
    have n3 : vec2 (-1) (-1) ≠ vec2 1 1 := fun h => by
      have := congrFun h 0; simp [vec2] at this
    constructor
    · unfold thurstonNorm whiteheadVerts
      simp only [List.foldl, hd]
      show _ = (u 0).natAbs + (u 1).natAbs
      omega
    · unfold OpenFaceCone whiteheadVerts
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hd,
        ne_eq, not_true_eq_false, false_imp_iff, true_and, n1, n2, n3, not_false_eq_true,
        forall_const]
      show _ ↔ 0 < u 0 ∧ 0 < u 1
      omega
