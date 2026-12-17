import OMAStatements.S_mo_310397
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

namespace OMA.P_mo_310397
open OMA.S_mo_310397

lemma theta_theta (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    unitaryTheta n (unitaryTheta n g) = g := by
  have hsq : unitaryLAction n (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
    have h0 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
    rw [h0, map_one]
  have h1 : unitaryLAction n (Multiplicative.ofAdd (1 : ZMod 2)) = unitaryTheta n := by
    change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then 1 else unitaryTheta n) = _
    rw [toAdd_ofAdd, if_neg (by decide)]
  have hmul := map_mul (unitaryLAction n) (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2))
  rw [hsq, h1] at hmul
  have hg := congr_arg (fun e : MulAut _ => e g) hmul.symm
  simpa using hg

lemma phi_entry (n : ℕ) (i j : Fin n) : Phi n i j = if j = i.rev then (-1 : ℂ) ^ i.val else 0 := by
  simp only [Phi, Matrix.of_apply]
  have : (i.val + j.val + 1 = n) ↔ j = i.rev := by
    rw [Fin.ext_iff, Fin.val_rev]; omega
  by_cases h : j = i.rev
  · rw [if_pos (this.2 h), if_pos h]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

lemma theta_diag (n : ℕ) (α : Fin n → ℂ) (hα : ∀ i, α i ≠ 0) :
    unitaryTheta n (diagGL α hα) = diagGL (fun i => (α i.rev)⁻¹) (fun i => inv_ne_zero (hα i.rev)) := by
  have key : PhiGL n * invTransposeAut n (diagGL α hα) =
      diagGL (fun i => (α i.rev)⁻¹) (fun i => inv_ne_zero (hα i.rev)) * PhiGL n := by
    apply Units.ext
    change Phi n * (Matrix.diagonal (fun i => (α i)⁻¹)).transpose =
      Matrix.diagonal (fun i : Fin n => (α i.rev)⁻¹) * Phi n
    rw [Matrix.diagonal_transpose]
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, phi_entry]
    by_cases h : j = i.rev
    · subst h; simp only [if_true]; ring
    · simp [h]
  change PhiGL n * invTransposeAut n (diagGL α hα) * (PhiGL n)⁻¹ = _
  rw [key, mul_inv_cancel_right]

lemma prod_roots (d : ℕ) (hd : 0 < d) (y : ℂ) :
    ∏ k : Fin d, (1 - (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) ^ k.val * y) = 1 - y ^ d := by
  have hζ := Complex.isPrimitiveRoot_exp d hd.ne'
  have : NeZero d := ⟨hd.ne'⟩
  have h := hζ.pow_sub_pow_eq_prod_sub_mul 1 y hd
  rw [one_pow] at h
  rw [h]
  refine Finset.prod_bij (fun k _ => (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) ^ k.val)
    ?_ ?_ ?_ ?_
  · intro k _
    rw [Polynomial.mem_nthRootsFinset hd]
    rw [← pow_mul, mul_comm k.val d, pow_mul, hζ.pow_eq_one, one_pow]
  · intro a _ b _ hab
    exact Fin.ext (hζ.pow_inj a.2 b.2 hab)
  · intro μ hμ
    obtain ⟨i, hi, he⟩ := hζ.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hd 1).1 hμ)
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, he⟩
  · intro k _
    rfl

lemma one_sub_smul_diag (n : ℕ) (c : ℂ) (β : Fin n → ℂ) :
    (1 : Matrix (Fin n) (Fin n) ℂ) - c • Matrix.diagonal β = Matrix.diagonal (fun i => 1 - c * β i) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma bc_pow (n d : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (x : Multiplicative (ZMod d)) (k : ℕ) :
    (⟨fun _ => g, x⟩ : LGroupResGL n d) ^ k = ⟨fun _ => g ^ k, x ^ k⟩ := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply SemidirectProduct.ext
    · funext j; exact (pow_zero g).symm
    · exact (pow_zero x).symm
  | succ k ih =>
    rw [pow_succ, ih]
    apply SemidirectProduct.ext
    · funext j
      change g ^ k * g = g ^ (k + 1)
      rw [pow_succ]
    · change x ^ k * x = x ^ (k + 1)
      rw [pow_succ]

end OMA.P_mo_310397

/-- Base change maps are injective on components; theta conjugates diagonal matrices by index reversal (signs cancel); roots-of-unity factorization of 1 - y^d gives the Euler factor identity. -/
theorem OMA.solution : type_of% @OMA.S_mo_310397.main := by
  open OMA.S_mo_310397 OMA.P_mo_310397 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, MonoidHom.ext fun p => rfl⟩
    intro p q h
    exact SemidirectProduct.ext (congrArg (fun r => r.left.1) h) (congrArg (fun r => r.right) h)
  · intro n α hα
    change (diagGL α hα, unitaryTheta n (diagGL α hα)) = _
    rw [theta_diag]
  · intro n g
    refine ⟨?_, ?_⟩
    · rw [pow_two]
      apply SemidirectProduct.ext
      · have hr : resGL2LAction n (Multiplicative.ofAdd (1 : ZMod 2)) = MulEquiv.prodComm := by
          change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then 1
            else MulEquiv.prodComm) = _
          rw [toAdd_ofAdd, if_neg (by decide)]
        change (g, unitaryTheta n g) * resGL2LAction n (Multiplicative.ofAdd (1 : ZMod 2))
          (g, unitaryTheta n g) = (g * unitaryTheta n g, unitaryTheta n g * g)
        rw [hr]
        rfl
      · change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1
        decide
    · rw [map_mul, theta_theta]
      group
  · intro n α hα
    rw [theta_diag]
    change (Matrix.diagonal α * Matrix.diagonal (fun i : Fin n => (α i.rev)⁻¹)).det = 1
    rw [Matrix.diagonal_mul_diagonal, Matrix.det_diagonal, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib]
    have : ∏ i : Fin n, α i.rev = ∏ i : Fin n, α i :=
      Fintype.prod_equiv Fin.revPerm _ _ (fun i => rfl)
    rw [this, mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 (fun i _ => hα i))]
  · intro n d hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q h
      exact Prod.ext (congrFun (congrArg (fun r => r.left) h) 0) (congrArg (fun r => r.right) h)
    · intro g x
      rfl
    · intro g
      change (⟨fun _ => g, Multiplicative.ofAdd (1 : ZMod d)⟩ : LGroupResGL n d) ^ d = _
      rw [bc_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]
      rfl
    · intro X α
      rw [Matrix.diagonal_pow, one_sub_smul_diag, Matrix.det_diagonal]
      simp_rw [one_sub_smul_diag, Matrix.det_diagonal]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Pi.pow_apply, ← mul_pow, ← prod_roots d hd (X * α i)]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      ring
