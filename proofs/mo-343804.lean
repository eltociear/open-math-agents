import OMAStatements.S_mo_343804
import Mathlib.Tactic

namespace OMA.P_mo_343804
open OMA.S_mo_343804

theorem q_assoc {K : Type} [Field K] (x y z : Fin 4 → K) :
    quatMul (quatMul x y) z = quatMul x (quatMul y z) := by
  funext r
  fin_cases r <;> simp [quatMul] <;> ring

theorem q_one {K : Type} [Field K] (x : Fin 4 → K) :
    quatMul quatOne x = x ∧ quatMul x quatOne = x := by
  constructor <;> funext r <;> fin_cases r <;> simp [quatMul, quatOne]

theorem q_central {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (x : Fin 4 → K) :
    (∀ y : Fin 4 → K, quatMul x y = quatMul y x) ↔ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · intro h
    have e3 : x 3 = -x 3 := by
      have := congrFun (h (quatBasis 1)) 2
      simpa [quatMul, quatBasis] using this
    have e2 : -x 2 = x 2 := by
      have := congrFun (h (quatBasis 1)) 3
      simpa [quatMul, quatBasis] using this
    have e1 : x 1 = -x 1 := by
      have := congrFun (h (quatBasis 2)) 3
      simpa [quatMul, quatBasis] using this
    refine ⟨?_, ?_, ?_⟩
    · have : (2 : K) * x 1 = 0 := by linear_combination e1
      exact (mul_eq_zero.mp this).resolve_left h2
    · have : (2 : K) * x 2 = 0 := by linear_combination -e2
      exact (mul_eq_zero.mp this).resolve_left h2
    · have : (2 : K) * x 3 = 0 := by linear_combination e3
      exact (mul_eq_zero.mp this).resolve_left h2
  · rintro ⟨h1, h2', h3⟩ y
    funext r
    fin_cases r <;> simp [quatMul, h1, h2', h3] <;> ring

set_option maxHeartbeats 2000000 in
theorem q_envel1 {K : Type} [Field K] (h4 : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) = T := by
  funext r c
  fin_cases r <;> fin_cases c <;>
    simp [quatEnvel, quatEnvelInv, quatMul, quatBasis, Fin.sum_univ_four] <;>
    field_simp <;> ring

set_option maxHeartbeats 2000000 in
theorem q_envel2 {K : Type} [Field K] (h4 : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvelInv (quatEnvel T) = T := by
  funext r c
  fin_cases r <;> fin_cases c <;>
    simp [quatEnvel, quatEnvelInv, quatMul, quatBasis, Fin.sum_univ_four] <;>
    field_simp <;> ring

theorem q_sep_mu {K : Type} [Field K] (h4 : (4 : K) ≠ 0) :
    (fun r => ∑ a : Fin 4, ∑ b : Fin 4,
      quatSepIdem (K := K) a b * quatMul (quatBasis a) (quatBasis b) r) = quatOne := by
  funext r
  fin_cases r <;>
    simp [quatSepIdem, quatOne, quatMul, quatBasis, Fin.sum_univ_four] <;>
    field_simp <;> ring

theorem q_sep_comm {K : Type} [Field K] (x : Fin 4 → K) (p q : Fin 4) :
    (∑ a : Fin 4, ∑ b : Fin 4,
      x a * quatSepIdem (K := K) b q * quatMul (quatBasis a) (quatBasis b) p) =
    (∑ a : Fin 4, ∑ b : Fin 4,
      quatSepIdem (K := K) p a * x b * quatMul (quatBasis a) (quatBasis b) q) := by
  fin_cases p <;> fin_cases q <;>
    simp [quatSepIdem, quatMul, quatBasis, Fin.sum_univ_four] <;> ring

set_option maxHeartbeats 2000000 in
theorem q_b1b2 {K : Type} [Field K] (U : Fin 4 → Fin 4 → Fin 4 → K) :
    quatB1 (quatB2 U) = 0 := by
  funext r
  fin_cases r <;>
    simp [quatB1, quatB2, quatMul, quatBasis, Fin.sum_univ_four] <;> ring

theorem q_trd {K : Type} [Field K] (T : Fin 4 → Fin 4 → K) : quatTrd (quatB1 T) = 0 := by
  simp [quatTrd, quatB1, quatMul, quatBasis, Fin.sum_univ_four]

theorem q_b1s0 {K : Type} [Field K] (h4 : (4 : K) ≠ 0) (x : Fin 4 → K) :
    quatB1 (quatS0 x) = x - x 0 • quatOne := by
  funext r
  fin_cases r <;>
    simp [quatB1, quatS0, quatSepIdem, quatOne, quatMul, quatBasis, Fin.sum_univ_four] <;>
    field_simp <;> ring

set_option maxHeartbeats 4000000 in
theorem q_homotopy {K : Type} [Field K] (h4 : (4 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) + quatS0 (quatB1 T) = T := by
  funext p q
  fin_cases p <;> fin_cases q <;>
    simp [quatB1, quatB2, quatS0, quatS1, quatSepIdem, quatMul, quatBasis, Fin.sum_univ_four] <;>
    field_simp <;> ring

theorem c_hom {K : Type} [Field K] (x y : Fin 4 → Fin 2 → K) :
    quatCplxToMat2 (quatCplxMul x y) = cplxMatMul (quatCplxToMat2 x) (quatCplxToMat2 y) := by
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [quatCplxToMat2, quatCplxMul, cplxMatMul, cplxMul] <;> ring

theorem c_inv1 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (x : Fin 4 → Fin 2 → K) :
    mat2ToQuatCplx (quatCplxToMat2 x) = x := by
  funext r k
  fin_cases r <;> fin_cases k <;>
    simp [quatCplxToMat2, mat2ToQuatCplx, cplxMul] <;> field_simp <;> ring

theorem c_inv2 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (A : Fin 2 → Fin 2 → Fin 2 → K) :
    quatCplxToMat2 (mat2ToQuatCplx A) = A := by
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [quatCplxToMat2, mat2ToQuatCplx, cplxMul] <;> field_simp <;> ring

theorem m_b1b2 {R : Type} [CommRing R] {n : ℕ}
    (U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R) : matB1 (matB2 U) = 0 := by
  funext a d
  have e1 : (∑ b : Fin n, ∑ c : Fin n, U a c c b b d) = ∑ b : Fin n, ∑ c : Fin n, U a b b c c d :=
    Finset.sum_comm
  have e2 : (∑ b : Fin n, ∑ c : Fin n, U c b b d a c) = ∑ b : Fin n, ∑ c : Fin n, U b c c d a b :=
    Finset.sum_comm
  have e3 : (∑ b : Fin n, ∑ c : Fin n, U b d a c c b) = ∑ b : Fin n, ∑ c : Fin n, U c d a b b c :=
    Finset.sum_comm
  simp only [matB1, matB2, Pi.zero_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [e1, e2, e3]
  ring

theorem m_tr0b1 {R : Type} [CommRing R] {n : ℕ}
    (T : Fin n → Fin n → Fin n → Fin n → R) : matTr0 (matB1 T) = 0 := by
  have e : (∑ a : Fin n, ∑ b : Fin n, T b a a b) = ∑ a : Fin n, ∑ b : Fin n, T a b b a :=
    Finset.sum_comm
  simp only [matTr0, matB1, Finset.sum_sub_distrib]
  rw [e, sub_self]

theorem m_tr1b2 {R : Type} [CommRing R] {n : ℕ}
    (U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R) :
    matTr1 (matB2 U) = matTr2 U := by
  have e1 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, U a c c b b a) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, U a b b c c a :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  have e2 : (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, U c b b a a c) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, U a b b c c a := by
    calc (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, U c b b a a c)
        = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n, U c b b a a c :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n, U c b b a a c := Finset.sum_comm
      _ = ∑ c : Fin n, ∑ b : Fin n, ∑ a : Fin n, U c b b a a c :=
          Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
  simp only [matTr1, matB2, matTr2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [e1, e2]
  ring

theorem m_tr_iota {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : R) :
    matTr0 (matIota0 hn r) = r ∧ matTr1 (matIota1 hn r) = r := by
  constructor
  · simp only [matTr0, matIota0]
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [matTr1, matIota1]
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n), Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem m_b1h0 {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Fin n → R) :
    matB1 (matH0 hn A) = A - matIota0 hn (matTr0 A) := by
  funext a d
  simp only [matB1, matH0, matIota0, matTr0, Pi.sub_apply, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases h : a = (⟨0, hn⟩ : Fin n) ∧ d = (⟨0, hn⟩ : Fin n)
    · simp [h.1, h.2]
    · have h' : ¬ (d = (⟨0, hn⟩ : Fin n) ∧ a = (⟨0, hn⟩ : Fin n)) := fun hh => h ⟨hh.2, hh.1⟩
      simp [h, h']

theorem m_homotopy {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (T : Fin n → Fin n → Fin n → Fin n → R) :
    matB2 (matH1 hn T) + matH0 hn (matB1 T) = T := by
  funext a d e f
  have e0 : (∑ b : Fin n, if b = (⟨0, hn⟩ : Fin n) ∧ b = (⟨0, hn⟩ : Fin n) then T a d e f else 0) =
      T a d e f := by
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Pi.add_apply, matB2, matH1, matH0, matB1, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, e0]
  by_cases h : d = (⟨0, hn⟩ : Fin n) ∧ e = (⟨0, hn⟩ : Fin n)
  · simp only [h, and_self, if_true, Finset.sum_sub_distrib]
    ring
  · simp [h]

end OMA.P_mo_343804

open OMA.S_mo_343804 OMA.P_mo_343804 in
/-- The quaternion and complexification identities are checked entrywise in the standard basis; the Morita statements for matrix algebras follow by exchanging the order of finite sums. -/
theorem OMA.solution : type_of% @OMA.S_mo_343804.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ h2
    have h4 : (4 : K) ≠ 0 := by
      have e : (4 : K) = 2 * 2 := by norm_num
      rw [e]
      exact mul_ne_zero h2 h2
    exact ⟨q_assoc, q_one, q_central h2, fun T => ⟨q_envel1 h4 T, q_envel2 h4 T⟩, q_sep_mu h4,
      q_sep_comm, q_b1b2, q_trd, q_b1s0 h4, q_homotopy h4⟩
  · intro K _ h2
    exact ⟨c_hom, c_inv1 h2, c_inv2 h2⟩
  · intro R _ n hn
    exact ⟨m_b1b2, m_tr0b1, m_tr1b2, m_tr_iota hn, m_b1h0 hn, m_homotopy hn⟩
