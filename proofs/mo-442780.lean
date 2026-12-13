import OMAStatements.S_mo_442780
import Mathlib

namespace OMA.P_mo_442780

noncomputable def rot (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]

theorem rot_mul (a b : ℝ) : rot a * rot b = rot (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

theorem rot_zero : rot 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

theorem rot_pow (φ : ℝ) (n : ℕ) : rot φ ^ n = rot (n * φ) := by
  induction n with
  | zero => simp [rot_zero]
  | succ n ih =>
    rw [pow_succ, ih, rot_mul]
    congr 1
    push_cast
    ring

theorem rot_eq_one_iff (φ : ℝ) : rot φ = 1 ↔ ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = φ := by
  rw [← Real.cos_eq_one_iff]
  constructor
  · intro h
    have h1 := congrFun (congrFun h 0) 0
    simpa [rot] using h1
  · intro h
    have hs : Real.sin φ = 0 := by
      have h1 := Real.sin_sq_add_cos_sq φ
      rw [h] at h1
      have h2 : Real.sin φ ^ 2 = 0 := by linarith
      exact (pow_eq_zero_iff two_ne_zero).mp h2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot, h, hs]

theorem key (θ : ℝ) :
    (∃ n : ℕ, 0 < n ∧ rot (2 * θ) ^ n = 1) ↔ ∃ q : ℚ, θ = (q : ℝ) * Real.pi := by
  constructor
  · rintro ⟨n, hn, h⟩
    rw [rot_pow, rot_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    refine ⟨(k : ℚ) / (n : ℚ), ?_⟩
    push_cast
    rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hn']
    linear_combination (1 / 2 : ℝ) * hk
  · rintro ⟨q, rfl⟩
    refine ⟨q.den, q.den_pos, ?_⟩
    rw [rot_pow, rot_eq_one_iff]
    have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [Rat.cast_def]
      field_simp
    exact ⟨q.num, by linear_combination (-2 * Real.pi) * hq⟩

theorem fin_iff (φ : ℝ) :
    (Set.range (fun n : ℕ => rot φ ^ n)).Finite ↔ ∃ n : ℕ, 0 < n ∧ rot φ ^ n = 1 := by
  constructor
  · intro hfin
    have hni : ¬ Function.Injective (fun n : ℕ => rot φ ^ n) :=
      fun hinj => (Set.infinite_range_of_injective hinj) hfin
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    wlog h : a < b generalizing a b with H
    · exact H b a hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne))
    refine ⟨b - a, Nat.sub_pos_of_lt h, ?_⟩
    have hab' : rot (a * φ) = rot (b * φ) := by
      rw [← rot_pow, ← rot_pow]
      exact hab
    have h1 : rot (-(a * φ)) * rot (a * φ) = rot (-(a * φ)) * rot (b * φ) := by rw [hab']
    rw [rot_mul, rot_mul, neg_add_cancel, rot_zero] at h1
    have e : ((b - a : ℕ) : ℝ) * φ = -(a * φ) + b * φ := by
      rw [Nat.cast_sub h.le]
      ring
    rw [rot_pow, e]
    exact h1.symm
  · rintro ⟨n, hn, h⟩
    apply ((Finset.range n).image (fun k => rot φ ^ k)).finite_toSet.subset
    rintro _ ⟨m, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨m % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), (pow_eq_pow_mod m h).symm⟩)

end OMA.P_mo_442780

/-- The product of the two reflections is the rotation by 2θ, whose n-th power is the rotation by 2nθ; it is the identity iff nθ is an integer multiple of π, and the cyclic group it generates is finite iff some positive power is the identity. -/
theorem OMA.solution : type_of% @OMA.S_mo_442780.main := by
  intro θ R0 Rθ
  have hM : Rθ * R0 = OMA.P_mo_442780.rot (2 * θ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [R0, Rθ, OMA.P_mo_442780.rot]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [R0]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [Rθ] <;>
      linarith [Real.sin_sq_add_cos_sq (2 * θ)]
  · rw [hM]
    exact (OMA.P_mo_442780.fin_iff _).trans (OMA.P_mo_442780.key θ)
  · rw [hM]
    exact OMA.P_mo_442780.key θ
