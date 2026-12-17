import OMAStatements.S_mo_352492
import Mathlib.Analysis.Real.Pi.Bounds

namespace OMA.P_mo_352492
open OMA.S_mo_352492

theorem e1 (x : O5) : emb1 x = (x.re : ℝ) + (x.im : ℝ) * ((1 + Real.sqrt 5) / 2) := rfl
theorem e2 (x : O5) : emb2 x = (x.re : ℝ) + (x.im : ℝ) * ((1 - Real.sqrt 5) / 2) := rfl

theorem int_zero (n : ℤ) (h : |(n : ℝ)| < 1) : n = 0 := by
  rw [abs_lt] at h
  have a : (n : ℝ) < 1 := h.2
  have b : (-1 : ℝ) < n := h.1
  have a' : n < 1 := by exact_mod_cast a
  have b' : -1 < n := by exact_mod_cast b
  omega

theorem key (x : O5) (h1 : |emb1 x| < 1) (h2 : |emb2 x| < 1) : x = 0 := by
  have s5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [e1, abs_lt] at h1; rw [e2, abs_lt] at h2
  have him : x.im = 0 := by
    apply int_zero
    rw [abs_lt]; constructor <;> nlinarith
  rw [him] at h1 h2
  simp at h1
  have hre : x.re = 0 := by
    apply int_zero; rw [abs_lt]; exact h1
  ext <;> simp [him, hre]

theorem ent1 (A : Matrix.SpecialLinearGroup (Fin 2) O5) (i j : Fin 2) :
    (hilbertModularEmb A).1.1 i j = emb1 (A i j) := rfl
theorem ent2 (A : Matrix.SpecialLinearGroup (Fin 2) O5) (i j : Fin 2) :
    (hilbertModularEmb A).2.1 i j = emb2 (A i j) := rfl

theorem one1 (f : O5 →+* ℝ) (i j : Fin 2) :
    f ((1 : Matrix (Fin 2) (Fin 2) O5) i j) = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem part1 : Function.Injective hilbertModularEmb := by
  intro A B h
  have h1 := congrArg (fun p => p.1.1) h
  have h2 := congrArg (fun p => p.2.1) h
  apply Subtype.ext; refine Matrix.ext fun i j => ?_
  have k1 := congrFun (congrFun h1 i) j
  have k2 := congrFun (congrFun h2 i) j
  simp only [ent1, ent2] at k1 k2
  have := key (A i j - B i j) (by rw [map_sub, k1, sub_self]; simp)
    (by rw [map_sub, k2, sub_self]; simp)
  exact sub_eq_zero.mp this

theorem part2 (A : Matrix.SpecialLinearGroup (Fin 2) O5)
    (h1 : ∀ i j : Fin 2, |(hilbertModularEmb A).1.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < 1)
    (h2 : ∀ i j : Fin 2, |(hilbertModularEmb A).2.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < 1) :
    A = 1 := by
  apply Subtype.ext; refine Matrix.ext fun i j => ?_
  have := key (A i j - (1 : Matrix (Fin 2) (Fin 2) O5) i j)
    (by rw [map_sub, one1]; exact h1 i j) (by rw [map_sub, one1]; exact h2 i j)
  simpa [sub_eq_zero] using this

/-- unipotent element with upper entry `u`. -/
def U (u : O5) : Matrix.SpecialLinearGroup (Fin 2) O5 :=
  ⟨!![1, u; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem U_ne (u : O5) (hu : u ≠ 0) : U u ≠ 1 := by
  intro h
  have := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) O5 => A 0 1) h
  simp [U] at this
  exact hu this

theorem part3 (ε : ℝ) (hε : 0 < ε) : ∃ A : Matrix.SpecialLinearGroup (Fin 2) O5,
      A ≠ 1 ∧ ∀ i j : Fin 2,
        |(hilbertModularEmb A).1.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| < ε := by
  have s5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s3 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set w : O5 := ⟨-1, 1⟩
  have hw : emb1 w = (Real.sqrt 5 - 1) / 2 := by rw [e1]; push_cast; ring
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (Real.sqrt 5 - 1) / 2 < 1 by linarith)
  have hpos : 0 < ((Real.sqrt 5 - 1) / 2) ^ n := by apply pow_pos; linarith
  refine ⟨U (w ^ n), U_ne _ ?_, ?_⟩
  · intro h0
    have := congrArg emb1 h0
    rw [map_pow, hw, map_zero] at this
    linarith
  · intro i j
    rw [ent1]
    fin_cases i <;> fin_cases j <;> simp [U, map_pow, hw, hε]
    rw [abs_of_pos (by linarith : (0:ℝ) < (Real.sqrt 5 - 1) / 2)]; exact hn

theorem part4 : ∃ A : Matrix.SpecialLinearGroup (Fin 2) O5,
      A ≠ 1 ∧
      ((hilbertModularEmb A).1.1 - 1) ^ 2 = 0 ∧
      ((hilbertModularEmb A).2.1 - 1) ^ 2 = 0 := by
  refine ⟨U 1, U_ne 1 one_ne_zero, ?_, ?_⟩
  · rw [sq]; refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.sub_apply, ent1]
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.one_apply]
  · rw [sq]; refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.sub_apply, ent2]
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.one_apply]

theorem part5 : prasadEPVol 2 5 (2 * Real.pi ^ 4 / (75 * Real.sqrt 5)) 1 = 1 / 15 := by
  have h5 : 0 < Real.sqrt 5 := by positivity
  have hp := Real.pi_pos
  unfold prasadEPVol
  field_simp
  ring

theorem part6 : prasadEPVol 4 725 (2 / 15 * (2 * Real.pi ^ 2) ^ 4 / (725 * Real.sqrt 725)) 1 / 4
    = 1 / 15 := by
  have h5 : 0 < Real.sqrt 725 := by positivity
  have hp := Real.pi_pos
  unfold prasadEPVol
  field_simp
  ring

theorem part7 (D ζ₂ prodRam : ℝ) (hD : 8 ≤ D) (hz : 1 ≤ ζ₂) (hr : 1 ≤ prodRam) :
    1 / 15 < prasadEPVol 2 D ζ₂ prodRam := by
  have hp := Real.pi_pos
  have hp2 := Real.pi_lt_d2
  have s : 2 < Real.sqrt D := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  unfold prasadEPVol
  have q : Real.pi ^ 2 < 10 := by nlinarith
  have q0 : 0 < Real.pi ^ 2 := by positivity
  have h4 : (2 * Real.pi ^ 2) ^ 2 < 400 := by nlinarith
  have hpos : 0 < (2 * Real.pi ^ 2) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, lt_div_iff₀ hpos]
  have : 16 ≤ D * Real.sqrt D := by nlinarith
  have : 16 ≤ D * Real.sqrt D * ζ₂ * prodRam := by
    have := mul_le_mul this (mul_le_mul hz hr zero_le_one (by linarith)) (by norm_num)
      (by positivity)
    nlinarith
  nlinarith

end OMA.P_mo_352492

open OMA.P_mo_352492 in
/-- An element whose two real embeddings are both < 1 in absolute value vanishes (difference is im·√5); unipotents give parts 3-4; covolume parts are arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_352492.main :=
  ⟨part1, part2, part3, part4, part5, part6, part7⟩
