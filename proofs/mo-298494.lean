import OMAStatements.S_mo_298494
import Mathlib
namespace OMA.P_mo_298494
open OMA.S_mo_298494

def z0 : Config := ⟨fun i => ((i : ℕ) : ℂ), by
  intro a b h
  simp only [Nat.cast_inj] at h
  exact Fin.ext h⟩

def z2 : Config := ⟨fun i => 2 * ((i : ℕ) : ℂ), by
  intro a b h
  simp only [mul_eq_mul_left_iff, Nat.cast_inj, two_ne_zero, or_false] at h
  exact Fin.ext h⟩

lemma diff_ne (z : Config) {i j : Fin 5} (h : i ≠ j) : diff z i j ≠ 0 := by
  unfold diff
  exact sub_ne_zero.mpr (fun e => h (z.2 e))

lemma diff_affine {z w : Config} {a b : ℂ} (hw : ∀ i, w.val i = a * z.val i + b) (i j : Fin 5) :
    diff w i j = a * diff z i j := by
  unfold diff; rw [hw, hw]; ring

end OMA.P_mo_298494

open OMA.S_mo_298494 OMA.P_mo_298494 in
/-- Scaling by 2 is affine but doubles z_i - z_j (so it does not descend); the ratio is affine-invariant. -/
theorem OMA.solution : type_of% @OMA.S_mo_298494.main := by
  intro i j hij
  refine ⟨?_, ?_, ?_⟩
  · rintro Y T ⟨f, hf⟩
    have hq : Quot.mk affine z0 = Quot.mk affine z2 :=
      Quot.sound ⟨2, 0, two_ne_zero, fun i => by simp [z0, z2]⟩
    have h1 := hf z0
    have h2 := hf z2
    rw [hq, h2, diff_affine (z := z0) (a := 2) (b := 0) (fun i => by simp [z0, z2])] at h1
    have hne := diff_ne z0 hij
    have : diff z0 i j = 0 := by linear_combination h1
    exact hne this
  · intro z
    unfold omegaForm
    exact div_self (diff_ne z hij)
  · intro k l hkl
    refine ⟨Quot.lift (fun z => diff z i j / diff z k l) ?_, fun z => rfl⟩
    rintro z w ⟨a, b, ha, hw⟩
    rw [diff_affine hw, diff_affine hw, mul_div_mul_left _ _ ha]
