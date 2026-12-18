import OMAStatements.S_mo_470698
import Mathlib

namespace OMA.P_mo_470698
open OMA.S_mo_470698

theorem alt_expand {n : ℕ} (x : Fin n → ℂ) (hx0 : ∀ i, x i ≠ 0) (k : Fin n → ℤ) :
    alternant x (fun i => k i + (i.val : ℤ)) =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((∏ i, x (σ i) ^ (i.val : ℤ)) * fourierMonomial x (k ∘ σ.symm)) := by
  rw [alternant, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  simp only [Matrix.of_apply, fourierMonomial]
  rw [Finset.prod_congr rfl fun i _ => zpow_add₀ (hx0 (σ i)) (k i) (i.val : ℤ),
    Finset.prod_mul_distrib, mul_comm]
  congr 1
  rw [← Equiv.prod_comp σ (fun i => x i ^ (k ∘ σ.symm) i)]
  simp

theorem vdm {n : ℕ} (x : Fin n → ℂ) :
    (Matrix.vandermonde x).det =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, x (σ i) ^ (i.val : ℤ) := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  simp [Matrix.vandermonde_apply, zpow_natCast]

theorem part1 (n : ℕ) (c : (Fin n → ℤ) → ℂ)
    (hc : ∀ (k : Fin n → ℤ) (σ : Equiv.Perm (Fin n)), c (k ∘ σ) = c k)
    (x : Fin n → ℂ) (hx0 : ∀ i, x i ≠ 0) (f : ℂ)
    (hf : HasSum (fun k => c k * fourierMonomial x k) f) :
    HasSum (fun k => c k * alternant x (fun i => k i + (i.val : ℤ)))
      (f * (Matrix.vandermonde x).det) := by
  have h : ∀ σ : Equiv.Perm (Fin n), HasSum (fun k => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((∏ i, x (σ i) ^ (i.val : ℤ)) * (c k * fourierMonomial x (k ∘ σ.symm))))
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((∏ i, x (σ i) ^ (i.val : ℤ)) * f)) := by
    intro σ
    refine HasSum.mul_left _ (HasSum.mul_left _ ?_)
    have e := (Equiv.arrowCongr σ (Equiv.refl ℤ)).hasSum_iff.2 hf
    have hfun : (fun k => c k * fourierMonomial x (k ∘ σ.symm)) =
        (fun k => c k * fourierMonomial x k) ∘ (Equiv.arrowCongr σ (Equiv.refl ℤ)) := by
      funext k
      show c k * fourierMonomial x (k ∘ σ.symm) = c (k ∘ σ.symm) * fourierMonomial x (k ∘ σ.symm)
      rw [hc k σ.symm]
    rw [hfun]; exact e
  have hs := hasSum_sum (s := Finset.univ) fun σ _ => h σ
  rw [vdm, Finset.mul_sum]
  convert hs using 1
  · funext k
    rw [alt_expand x hx0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  · refine Finset.sum_congr rfl fun σ _ => ?_
    ring

theorem gap {n : ℕ} (e : Fin n → ℤ) (he : StrictMono e) :
    ∀ t : ℕ, ∀ i j : Fin n, j.val = i.val + t → e i + t ≤ e j := by
  intro t
  induction t with
  | zero =>
    intro i j h
    have : j = i := Fin.ext (by omega)
    subst this; simp
  | succ t ih =>
    intro i j h
    have hlt : (⟨i.val + t, by omega⟩ : Fin n) < j := by
      show i.val + t < j.val; omega
    have h1 := ih i ⟨i.val + t, by omega⟩ rfl
    have h2 := he hlt
    push_cast; omega

theorem part2 (n : ℕ) (d : Fin n → ℤ) (hd : Function.Injective d) :
    ∃ (m : ℤ) (parts : Fin n → ℕ) (σ : Equiv.Perm (Fin n)), Monotone parts ∧
      (∀ i, d i = m + (parts (σ i) : ℤ) + ((σ i).val : ℤ)) ∧
      ∀ (x : Fin n → ℂ), (∀ i, x i ≠ 0) → Function.Injective x →
      alternant x d / (Matrix.vandermonde x).det =
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * (∏ i, x i) ^ m * schur x parts := by
  rcases n with _ | n
  · refine ⟨0, fun i => i.elim0, 1, fun i => i.elim0, fun i => i.elim0, fun x _ _ => ?_⟩
    simp [schur, alternant, Matrix.det_isEmpty]
  set τ := Tuple.sort d
  set e : Fin (n + 1) → ℤ := d ∘ τ with he_def
  have he : StrictMono e := (Tuple.monotone_sort d).strictMono_of_injective (hd.comp τ.injective)
  have hg := gap e he
  set m := e 0
  have hm : ∀ j : Fin (n + 1), m + j.val ≤ e j := fun j => hg j.val 0 j (by simp)
  refine ⟨m, fun j => (e j - m - j.val).toNat, τ.symm, ?_, ?_, ?_⟩
  · intro i j hij
    have := hg (j.val - i.val) i j (by have : i.val ≤ j.val := hij; omega)
    have hij' : i.val ≤ j.val := hij
    apply Int.toNat_le_toNat
    push_cast [Nat.cast_sub hij'] at this
    omega
  · intro i
    have h1 : d i = e (τ.symm i) := by simp [e]
    have h2 := hm (τ.symm i)
    rw [Int.toNat_of_nonneg (by omega), h1]
    ring
  · intro x hx0 _
    have hd' : ∀ j, d j = m + ((fun j => ((e j - m - j.val).toNat : ℤ) + (j.val : ℤ)) (τ.symm j)) := by
      intro j
      have h1 : d j = e (τ.symm j) := by simp [e]
      have h2 := hm (τ.symm j)
      simp only
      rw [Int.toNat_of_nonneg (by omega), h1]
      ring
    have hA : alternant x d = (∏ i, x i ^ m) * ((((Equiv.Perm.sign τ.symm : ℤˣ) : ℤ) : ℂ) *
        alternant x (fun j => ((e j - m - j.val).toNat : ℤ) + (j.val : ℤ))) := by
      rw [alternant, alternant, ← Matrix.det_permute', ← Matrix.det_mul_column]
      congr 1
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id]
      rw [hd' j, zpow_add₀ (hx0 i)]
    rw [hA, schur, Finset.prod_zpow]
    ring

end OMA.P_mo_470698

/-- Expand the alternant over permutations and reindex the symmetric Fourier sum by each
permutation; for the Schur form sort the exponents, factor out the minimum, and permute columns. -/
theorem OMA.solution : type_of% @OMA.S_mo_470698.main := by
  open OMA.S_mo_470698 OMA.P_mo_470698 in
  refine ⟨fun n c hc x hx0 f hf => ⟨part1 n c hc x hx0 f hf, fun hinj => ?_⟩,
    fun n d => ⟨fun hd x => ?_, part2 n d⟩⟩
  · have hV : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hinj
    have := (part1 n c hc x hx0 f hf).div_const (Matrix.vandermonde x).det
    rw [mul_div_cancel_right₀ _ hV] at this
    simpa only [mul_div_assoc] using this
  · simp only [Function.Injective, not_forall] at hd
    obtain ⟨i, j, hij, hne⟩ := hd
    exact Matrix.det_zero_of_column_eq hne fun k => by simp [hij]
