import OMAStatements.S_mo_218425
import Mathlib

namespace OMA.P_mo_218425

def T (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := fun i j => if i ≤ j then (1 : ℝ) else 0

def inv (m : ℕ) : (Fin m → ℝ) → (Fin m → ℝ) :=
  fun σ i => if h : (i : ℕ) + 1 < m then σ i - σ ⟨(i : ℕ) + 1, h⟩ else σ i

lemma mulVec_eq (m : ℕ) (x : Fin m → ℝ) (i : Fin m) :
    (T m).mulVec x i = ∑ j ∈ Finset.Ici i, x j := by
  have h : Finset.Ici i = Finset.univ.filter (fun j => i ≤ j) := by
    ext j
    simp
  rw [h, Finset.sum_filter]
  simp only [Matrix.mulVec, dotProduct, T]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

lemma diff (m : ℕ) (x : Fin m → ℝ) (i j : Fin m) (hij : i ≤ j) :
    (T m).mulVec x i - (T m).mulVec x j = ∑ k ∈ Finset.Ico i j, x k := by
  rw [mulVec_eq, mulVec_eq]
  have hsub : Finset.Ici j ⊆ Finset.Ici i := Finset.Ici_subset_Ici.2 hij
  have hsd : Finset.Ici i \ Finset.Ici j = Finset.Ico i j := by
    ext k
    simp [Finset.mem_Ico]
  rw [← Finset.sum_sdiff hsub, hsd]
  ring

lemma det_eq (m : ℕ) : (T m).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [T]
  · intro i j hij
    simp only [id] at hij
    simp [T, not_le.2 hij]

lemma inv_mul (m : ℕ) (x : Fin m → ℝ) : inv m ((T m).mulVec x) = x := by
  funext i
  unfold inv
  split_ifs with h
  · rw [diff m x i ⟨(i : ℕ) + 1, h⟩ (Fin.le_def.2 (by simp))]
    have hI : Finset.Ico i ⟨(i : ℕ) + 1, h⟩ = {i} := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_singleton, Fin.le_def, Fin.lt_def, Fin.ext_iff]
      omega
    rw [hI, Finset.sum_singleton]
  · rw [mulVec_eq]
    have hI : Finset.Ici i = {i} := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      have := k.2
      omega
    rw [hI, Finset.sum_singleton]

lemma mul_inv (m : ℕ) (σ : Fin m → ℝ) : (T m).mulVec (inv m σ) = σ := by
  have hu : IsUnit (T m) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_eq]; exact isUnit_one)
  obtain ⟨x, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu σ
  rw [inv_mul]

end OMA.P_mo_218425

open OMA.P_mo_218425 in
/-- The matrix is unitriangular so its determinant is 1, T x i is the tail sum of x from i, differences are interval sums, and the stated map inverts T. -/
theorem OMA.solution : type_of% @OMA.S_mo_218425.main := by
  intro m
  show (T m).det = 1 ∧ (∀ x : Fin m → ℝ, inv m ((T m).mulVec x) = x) ∧
    (∀ σ : Fin m → ℝ, (T m).mulVec (inv m σ) = σ) ∧
    (∀ x : Fin m → ℝ, (∀ i : Fin m, 0 ≤ x i) ↔
      ((∀ i : Fin m, 0 ≤ (T m).mulVec x i) ∧ Antitone ((T m).mulVec x))) ∧
    (∀ (x : Fin m → ℝ) (i j : Fin m), i ≤ j →
      (T m).mulVec x i - (T m).mulVec x j = ∑ k ∈ Finset.Ico i j, x k)
  refine ⟨det_eq m, inv_mul m, mul_inv m, ?_, diff m⟩
  intro x
  constructor
  · intro hx
    refine ⟨fun i => by rw [mulVec_eq]; exact Finset.sum_nonneg (fun j _ => hx j), ?_⟩
    intro i j hij
    have h1 := diff m x i j hij
    have h2 : 0 ≤ ∑ k ∈ Finset.Ico i j, x k := Finset.sum_nonneg (fun k _ => hx k)
    linarith
  · rintro ⟨h1, h2⟩ i
    have key : x i = inv m ((T m).mulVec x) i := (congrFun (inv_mul m x) i).symm
    rw [key]
    unfold inv
    split_ifs with h
    · have h3 := h2 (show i ≤ ⟨(i : ℕ) + 1, h⟩ from Fin.le_def.2 (by simp))
      linarith
    · exact h1 i
