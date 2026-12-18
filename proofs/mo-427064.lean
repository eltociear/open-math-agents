import OMAStatements.S_mo_427064
import Mathlib

namespace OMA.P_mo_427064
open OMA.S_mo_427064
open scoped ContDiff Matrix.Norms.Elementwise

theorem eval_smul {n : ℕ} (B : Tensor n) (c : ℝ) (u v : Vec n) :
    eval B (c • u) v = c • eval B u v := by
  ext k
  simp only [eval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem push_smul {n : ℕ} (A : Mat n) (B : Tensor n) (v : Vec n) (c : ℝ)
    (s : Vec n × Vec n) : push A B v (c • s) = c • push A B v s := by
  obtain ⟨s1, s2⟩ := s
  simp only [push, Prod.smul_mk, Matrix.mulVec_smul, eval_smul, smul_add]

theorem adm_smul {n : ℕ} (S : Rule n) (h : Admissible S) (c : ℝ) :
    Admissible (fun z => c • S z) := by
  obtain ⟨hsm, hnat, hhom⟩ := h
  refine ⟨hsm.const_smul c, ?_, ?_⟩
  · intro J K A B hJ hK hA hB hP v
    show c • S (J, A.mulVec v) = push A B v (c • S (K, v))
    rw [hnat J K A B hJ hK hA hB hP v, push_smul]
  · intro J hJ t ht v
    show c • S (J, t • v) = (t • (c • S (J, v)).1, t ^ 2 • (c • S (J, v)).2)
    rw [hhom J hJ t ht v]
    rw [Prod.smul_fst, Prod.smul_snd, smul_smul, smul_smul, Prod.smul_mk, smul_smul, smul_smul,
      mul_comm c t, mul_comm c (t ^ 2)]

end OMA.P_mo_427064

open OMA.P_mo_427064 OMA.S_mo_427064 in
/-- Rescaling the geodesic spray by the dimension-dependent constant n + 1 is admissible in
every dimension, but no single constant matches it in dimensions 1 and 2. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427064.main) := by
  rintro ⟨hgeo, huniq⟩
  obtain ⟨c, hc⟩ := huniq (fun n z => ((n : ℝ) + 1) • (@geodesic n) z)
    (fun n => adm_smul _ (hgeo n) _)
  have hval : ∀ n : ℕ, Valid ((1 : Mat n), (0 : Tensor n)) := by
    intro n
    refine ⟨Matrix.transpose_one, by simp, ?_⟩
    intro k i j; rfl
  have h1 := congrArg (fun s => s.1 0) (hc 1 _ (hval 1) (fun _ => 1))
  have h2 := congrArg (fun s => s.1 0) (hc 2 _ (hval 2) (fun _ => 1))
  simp [geodesic] at h1 h2
  norm_num at h1 h2
  linarith
