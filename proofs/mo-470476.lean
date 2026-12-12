import OMAStatements.S_mo_470476
import Mathlib

namespace OMA.P_mo_470476
open OMA.S_mo_470476

def tbl (l : List (List Int)) {n m : Nat} (i : Fin n) (j : Fin m) : Int :=
  (l.getD i.val []).getD j.val 0

theorem finSum_eq : ∀ (n : Nat) (f : Fin n → Int), finSum n f = ∑ i, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by
    rw [finSum, finSum_eq n, Fin.sum_univ_castSucc]
    rfl

theorem finSum4 (f : Fin 4 → Int) : finSum 4 f = f 0 + f 1 + f 2 + f 3 := by
  rw [finSum_eq, Fin.sum_univ_four]

theorem t00 : targetMat 0 0 = 0 := rfl
theorem t01 : targetMat 0 1 = 1 := rfl
theorem t02 : targetMat 0 2 = 1 := rfl
theorem t03 : targetMat 0 3 = 1 := rfl
theorem t10 : targetMat 1 0 = 1 := rfl
theorem t11 : targetMat 1 1 = 0 := rfl
theorem t12 : targetMat 1 2 = 2 := rfl
theorem t13 : targetMat 1 3 = 2 := rfl
theorem t20 : targetMat 2 0 = 1 := rfl
theorem t21 : targetMat 2 1 = 2 := rfl
theorem t22 : targetMat 2 2 = 0 := rfl
theorem t23 : targetMat 2 3 = 2 := rfl
theorem t30 : targetMat 3 0 = 1 := rfl
theorem t31 : targetMat 3 1 = 2 := rfl
theorem t32 : targetMat 3 2 = 2 := rfl
theorem t33 : targetMat 3 3 = 0 := rfl

theorem dvd_of_eq {k a b : Int} (h : k ∣ a) (e : a = b) : k ∣ b := e ▸ h

set_option maxHeartbeats 4000000 in
theorem det4_mul (M N : Fin 4 → Fin 4 → Int) :
    det4 (matMul 4 M N) = det4 M * det4 N := by
  simp only [det4, det3, matMul, finSum4]
  ring

theorem det_unimod (M : Fin 4 → Fin 4 → Int) (h : IsUnimodular 4 M) :
    det4 M = 1 ∨ det4 M = -1 := by
  obtain ⟨N, h1, _⟩ := h
  have h2 : det4 M * det4 N = 1 := by
    rw [← det4_mul, h1]
    decide +kernel
  exact Int.eq_one_or_neg_one_of_mul_eq_one h2

theorem even_of_split (n : Nat) (M A : Fin n → Fin n → Int)
    (h : ∀ i j, M i j = A i j + A j i) : IsEvenLattice n M := by
  intro v
  refine ⟨∑ i, ∑ j, v i * A i j * v j, ?_⟩
  simp only [quadForm, bilinForm, finSum_eq, h]
  have key : ∀ i, v i * ∑ j, (A i j + A j i) * v j =
      ∑ j, v i * A i j * v j + ∑ j, v j * A j i * v i := by
    intro i
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  simp only [key, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => v j * A j i * v i)]
  ring

def A4 : Fin 4 → Fin 4 → Int := tbl [[0,1,1,1],[0,0,2,2],[0,0,0,2],[0,0,0,0]]

def AK : Fin 22 → Fin 22 → Int := fun i j =>
  if i.val < j.val then k3LatticeMat i j else if i = j then k3LatticeMat i i / 2 else 0

def P4 : Fin 4 → Fin 4 → Int := tbl [[1,-5,-10,-10],[1,13,1,1],[1,-5,15,1],[1,-5,-10,4]]
def Q4 : Fin 4 → Fin 4 → Int :=
  tbl [[1050,1750,1750,1750],[-42,350,-154,-154],[-54,0,252,-198],[-450,0,0,450]]
def d4 : Fin 4 → Int := fun i => tbl [[18],[-450],[-700],[-84]] i (0 : Fin 1)

def colsQ : Fin 4 → Fin 8 → Int :=
  tbl [[1,0,0,0,0,0,0,0],[1,1,-1,-1,0,0,0,0],[1,1,0,0,-1,-1,0,0],[1,1,0,0,0,0,-1,-1]]
def colsP : Fin 4 → Fin 8 → Int :=
  tbl [[1,-1,0,0,0,0,0,0],[2,-1,-1,-1,-1,0,0,0],[2,-1,-1,0,0,-1,-1,0],[2,-1,0,-1,0,-1,0,-1]]
def colsK : Fin 4 → Fin 22 → Int := tbl [[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def NK : Fin 22 → Fin 22 → Int := tbl [[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-4,-7,-10,-8,-6,-4,-2,-5,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-7,-14,-20,-16,-12,-8,-4,-10,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-10,-20,-30,-24,-18,-12,-6,-15,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-8,-16,-24,-20,-15,-10,-5,-12,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-6,-12,-18,-15,-12,-8,-4,-9,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-4,-8,-12,-10,-8,-6,-3,-6,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-2,-4,-6,-5,-4,-3,-2,-3,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-5,-10,-15,-12,-9,-6,-3,-8,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-4,-7,-10,-8,-6,-4,-2,-5],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-7,-14,-20,-16,-12,-8,-4,-10],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10,-20,-30,-24,-18,-12,-6,-15],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-8,-16,-24,-20,-15,-10,-5,-12],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6,-12,-18,-15,-12,-8,-4,-9],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-4,-8,-12,-10,-8,-6,-3,-6],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-4,-6,-5,-4,-3,-2,-3],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-5,-10,-15,-12,-9,-6,-3,-8]]

theorem hodge4 : HasHodgeSignature 4 targetMat := by
  refine ⟨P4, Q4, 6300, d4, by decide, ?_, ?_, ?_, by decide +kernel⟩
  · funext i j
    revert i j
    decide +kernel
  · funext i j
    revert i j
    decide +kernel
  · funext i j
    revert i j
    decide +kernel

theorem negdef : ∀ v : Fin 4 → Int, bilinForm 4 targetMat (fun _ => 1) v = 0 →
    (∃ i : Fin 4, v i ≠ 0) → quadForm 4 targetMat v < 0 := by
  intro v h hne
  have hq : quadForm 4 targetMat v =
      2 * (v 0 * (v 1 + v 2 + v 3) + 2 * (v 1 * v 2 + v 1 * v 3 + v 2 * v 3)) := by
    simp only [quadForm, bilinForm, finSum4, t00, t01, t02, t03, t10, t11, t12, t13, t20, t21, t22, t23, t30, t31, t32, t33]
    ring
  have h' : 3 * v 0 + 5 * v 1 + 5 * v 2 + 5 * v 3 = 0 := by
    have h2 := h
    simp only [bilinForm, finSum4, t00, t01, t02, t03, t10, t11, t12, t13, t20, t21, t22, t23, t30, t31, t32, t33] at h2
    linarith
  have key : 3 * quadForm 4 targetMat v =
      -4 * (v 1 + v 2 + v 3) ^ 2 - 6 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    rw [hq]
    linear_combination (2 * (v 1 + v 2 + v 3)) * h'
  have hpos : 0 < v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    by_contra hc
    have a1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have a2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have a3 : v 3 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have a0 : v 0 = 0 := by omega
    obtain ⟨i, hi⟩ := hne
    have : ∀ j : Fin 4, v j = 0 := by
      intro j
      match j with
      | ⟨0, _⟩ => exact a0
      | ⟨1, _⟩ => exact a1
      | ⟨2, _⟩ => exact a2
      | ⟨3, _⟩ => exact a3
    exact hi (this i)
  nlinarith [sq_nonneg (v 1 + v 2 + v 3)]

theorem fin4_all {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro j
  match j with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

theorem primQ : IsPrimitiveIsometricEmbedding 4 8 targetMat (blQuadMat 6) colsQ := by
  refine ⟨by decide +kernel, ?_⟩
  intro k v _ h
  have g0 : k ∣ v 0 * (0) + v 1 * (-1) + v 2 * (0) + v 3 * (0) := by
    have h9 := h ⟨2, by decide⟩
    rw [finSum4] at h9
    exact h9
  have g1 : k ∣ v 0 * (0) + v 1 * (0) + v 2 * (-1) + v 3 * (0) := by
    have h9 := h ⟨4, by decide⟩
    rw [finSum4] at h9
    exact h9
  have g2 : k ∣ v 0 * (0) + v 1 * (0) + v 2 * (0) + v 3 * (-1) := by
    have h9 := h ⟨6, by decide⟩
    rw [finSum4] at h9
    exact h9
  have g3 : k ∣ v 0 * (1) + v 1 * (1) + v 2 * (1) + v 3 * (1) := by
    have h9 := h ⟨0, by decide⟩
    rw [finSum4] at h9
    exact h9
  have e1 : k ∣ v 1 := (dvd_neg).mp (dvd_of_eq g0 (by ring))
  have e2 : k ∣ v 2 := (dvd_neg).mp (dvd_of_eq g1 (by ring))
  have e3 : k ∣ v 3 := (dvd_neg).mp (dvd_of_eq g2 (by ring))
  have e0 : k ∣ v 0 := dvd_of_eq (dvd_sub (dvd_sub (dvd_sub g3 e1) e2) e3) (by ring)
  exact fin4_all e0 e1 e2 e3

theorem primP : IsPrimitiveIsometricEmbedding 4 8 targetMat (blP2Mat 7) colsP := by
  refine ⟨by decide +kernel, ?_⟩
  intro k v _ h
  have g0 : k ∣ v 0 * (0) + v 1 * (-1) + v 2 * (0) + v 3 * (0) := by
    have h9 := h ⟨4, by decide⟩
    rw [finSum4] at h9
    exact h9
  have g1 : k ∣ v 0 * (0) + v 1 * (0) + v 2 * (-1) + v 3 * (0) := by
    have h9 := h ⟨6, by decide⟩
    rw [finSum4] at h9
    exact h9
  have g2 : k ∣ v 0 * (0) + v 1 * (0) + v 2 * (0) + v 3 * (-1) := by
    have h9 := h ⟨7, by decide⟩
    rw [finSum4] at h9
    exact h9
  have g3 : k ∣ v 0 * (-1) + v 1 * (-1) + v 2 * (-1) + v 3 * (-1) := by
    have h9 := h ⟨1, by decide⟩
    rw [finSum4] at h9
    exact h9
  have e1 : k ∣ v 1 := (dvd_neg).mp (dvd_of_eq g0 (by ring))
  have e2 : k ∣ v 2 := (dvd_neg).mp (dvd_of_eq g1 (by ring))
  have e3 : k ∣ v 3 := (dvd_neg).mp (dvd_of_eq g2 (by ring))
  have e0 : k ∣ v 0 :=
    (dvd_neg).mp (dvd_of_eq (dvd_add (dvd_add (dvd_add g3 e1) e2) e3) (by ring))
  exact fin4_all e0 e1 e2 e3

theorem primK : IsPrimitiveIsometricEmbedding 4 22 targetMat k3LatticeMat colsK := by
  refine ⟨by decide +kernel, ?_⟩
  intro k v _ h
  have g0 : k ∣ v 0 * (1) + v 1 * (0) + v 2 * (0) + v 3 * (0) := by
    have h9 := h ⟨0, by decide⟩
    rw [finSum4] at h9
    exact h9
  have g1 : k ∣ v 0 * (0) + v 1 * (1) + v 2 * (0) + v 3 * (0) := by
    have h9 := h ⟨2, by decide⟩
    rw [finSum4] at h9
    exact h9
  have g2 : k ∣ v 0 * (0) + v 1 * (0) + v 2 * (1) + v 3 * (0) := by
    have h9 := h ⟨4, by decide⟩
    rw [finSum4] at h9
    exact h9
  have g3 : k ∣ v 0 * (0) + v 1 * (1) + v 2 * (1) + v 3 * (1) := by
    have h9 := h ⟨1, by decide⟩
    rw [finSum4] at h9
    exact h9
  have e0 : k ∣ v 0 := dvd_of_eq g0 (by ring)
  have e1 : k ∣ v 1 := dvd_of_eq g1 (by ring)
  have e2 : k ∣ v 2 := dvd_of_eq g2 (by ring)
  have e3 : k ∣ v 3 := dvd_of_eq (dvd_sub (dvd_sub g3 e1) e2) (by ring)
  exact fin4_all e0 e1 e2 e3

theorem k3_unimod : IsUnimodular 22 k3LatticeMat := by
  refine ⟨NK, ?_, ?_⟩
  · funext i j
    revert i j
    decide +kernel
  · funext i j
    revert i j
    decide +kernel

theorem mul_id (n : Nat) (A : Fin n → Fin n → Int) : matMul n A (matId n) = A := by
  funext i j
  simp [matMul, finSum_eq, matId]

theorem id_mul (n : Nat) (A : Fin n → Fin n → Int) : matMul n (matId n) A = A := by
  funext i j
  simp [matMul, finSum_eq, matId]

theorem bl_sq (r : Nat) : matMul (r + 1) (blP2Mat r) (blP2Mat r) = matId (r + 1) := by
  funext i j
  simp only [matMul, finSum_eq, blP2Mat, matId]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst h
      by_cases h0 : i.val = 0 <;> simp [h0]
    · simp [h]
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem bl_all (r : Nat) : IsSymmetric (r + 1) (blP2Mat r) ∧
    IsUnimodular (r + 1) (blP2Mat r) ∧ HasHodgeSignature (r + 1) (blP2Mat r) := by
  refine ⟨?_, ⟨blP2Mat r, bl_sq r, bl_sq r⟩, ?_⟩
  · intro i j
    simp only [blP2Mat]
    by_cases h : i = j
    · subst h
      rfl
    · simp [h, Ne.symm h]
  · have hs : matScale (r + 1) 1 (matId (r + 1)) = matId (r + 1) := by
      funext i j
      simp [matScale]
    have ht : matTranspose (r + 1) (matId (r + 1)) = matId (r + 1) := by
      funext i j
      simp [matTranspose, matId, eq_comm]
    refine ⟨matId (r + 1), matId (r + 1), 1, fun i => if i.val = 0 then 1 else -1,
      by decide, ?_, ?_, ?_, ?_⟩
    · rw [hs, mul_id]
    · rw [hs, mul_id]
    · rw [ht, id_mul, mul_id]
      rfl
    · intro i
      by_cases h : i.val = 0 <;> simp [h]

theorem sym4 : IsSymmetric 4 targetMat := by
  unfold IsSymmetric
  decide +kernel

theorem sym22 : IsSymmetric 22 k3LatticeMat := by
  unfold IsSymmetric
  decide +kernel

end OMA.P_mo_470476

/-- Explicit witnesses checked by kernel computation, plus multiplicativity of the 4x4 determinant
and a splitting `M = A + Aᵀ` for evenness. -/
theorem OMA.solution : type_of% @OMA.S_mo_470476.main := by
  refine ⟨⟨OMA.P_mo_470476.sym4, ?_, by decide, ?_, OMA.P_mo_470476.hodge4, ?_⟩,
    ⟨OMA.P_mo_470476.colsQ, OMA.P_mo_470476.primQ, by decide +kernel⟩,
    ⟨OMA.P_mo_470476.colsP, OMA.P_mo_470476.primP, by decide +kernel⟩,
    ⟨OMA.P_mo_470476.sym22, ?_, OMA.P_mo_470476.k3_unimod,
      OMA.P_mo_470476.colsK, OMA.P_mo_470476.primK⟩,
    OMA.P_mo_470476.det_unimod, OMA.P_mo_470476.bl_all⟩
  · exact OMA.P_mo_470476.even_of_split 4 _ OMA.P_mo_470476.A4 (by decide +kernel)
  · intro h
    have := OMA.P_mo_470476.det_unimod _ h
    revert this
    decide
  · intro e
    exact ⟨(by decide +kernel :
      0 < OMA.S_mo_470476.quadForm 4 OMA.S_mo_470476.targetMat (fun _ => 1)),
      OMA.P_mo_470476.negdef⟩
  · exact OMA.P_mo_470476.even_of_split 22 _ OMA.P_mo_470476.AK (by decide +kernel)
