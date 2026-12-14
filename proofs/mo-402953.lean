import OMAStatements.S_mo_402953
import Mathlib.Tactic

namespace OMA.P_mo_402953
open OMA.S_mo_402953

section
variable {I : Type*} [Fintype I] [DecidableEq I] (F : FusionDatum I)

theorem rot (i j k : I) : F.coeff i j k = F.coeff j (F.dual k) (F.dual i) := by
  have h := F.assoc i j (F.dual k) F.unit
  simp only [F.frobenius_unit, F.dual_dual] at h
  rw [Finset.sum_eq_single k, Finset.sum_eq_single (F.dual i)] at h
  · simpa [F.dual_dual] using h
  · intro r _ hr
    have : i ≠ F.dual r := fun e => hr (by rw [e, F.dual_dual])
    simp [this]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro r _ hr; simp [hr]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem key_nat (j m : I) :
    ∑ k, (∑ i, F.coeff i (F.dual i) k) * F.coeff j k m =
      ∑ k, (∑ i, F.coeff i (F.dual i) k) * F.coeff k j m := by
  have e : I ≃ I := Function.Involutive.toPerm F.dual F.dual_dual
  have he : ∀ r, (Function.Involutive.toPerm F.dual F.dual_dual) r = F.dual r := fun r => rfl
  calc ∑ k, (∑ i, F.coeff i (F.dual i) k) * F.coeff j k m
      = ∑ i, ∑ k, F.coeff i (F.dual i) k * F.coeff j k m := by
        simp only [Finset.sum_mul]; exact Finset.sum_comm
    _ = ∑ i, ∑ r, F.coeff j i r * F.coeff r (F.dual i) m :=
        Finset.sum_congr rfl fun i _ => (F.assoc j i (F.dual i) m).symm
    _ = ∑ r, ∑ i, F.coeff j r i * F.coeff i (F.dual r) m := rfl
    _ = ∑ r, ∑ i, F.coeff j (F.dual r) i * F.coeff i r m :=
        (Fintype.sum_equiv (Function.Involutive.toPerm F.dual F.dual_dual)
          (fun r => ∑ i, F.coeff j (F.dual r) i * F.coeff i r m)
          (fun r => ∑ i, F.coeff j r i * F.coeff i (F.dual r) m)
          (fun r => by rw [he, F.dual_dual])).symm
    _ = ∑ i, ∑ r, F.coeff j (F.dual r) i * F.coeff i r m := Finset.sum_comm
    _ = ∑ i, ∑ r, F.coeff (F.dual i) j r * F.coeff i r m :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by
          rw [rot F (F.dual i) j r, F.dual_dual]
    _ = ∑ i, ∑ k, F.coeff i (F.dual i) k * F.coeff k j m :=
        Finset.sum_congr rfl fun i _ => (F.assoc i (F.dual i) j m).symm
    _ = ∑ k, (∑ i, F.coeff i (F.dual i) k) * F.coeff k j m := by
        simp only [Finset.sum_mul]; exact Finset.sum_comm

variable {K : Type*} [Field K]

theorem basis_mul (i j k : I) : fMul F (fBasis i) (fBasis j) k = (F.coeff i j k : K) := by
  unfold fMul fBasis
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem basis_mul_left (a : I) (y : I → K) (r : I) :
    fMul F (fBasis a) y r = ∑ j, y j * (F.coeff a j r : K) := by
  unfold fMul fBasis
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem trace_mul (x y : I → K) : fTrace F (fMul F x y) = ∑ k, x (F.dual k) * y k := by
  unfold fTrace fMul
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (F.dual j)]
  · simp [F.frobenius_unit]
  · intro i _ hi; simp [F.frobenius_unit, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem cas_apply (k : I) : (fCasimir F : I → K) k = ∑ i, (F.coeff i (F.dual i) k : K) := by
  unfold fCasimir; simp only [basis_mul]

theorem central (x : I → K) : fMul F x (fCasimir F) = fMul F (fCasimir F) x := by
  funext m
  unfold fMul
  simp only [cas_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (Nat.cast : ℕ → K) (key_nat F j m)
  push_cast at h
  have e1 : ∀ k, x j * (∑ i, (F.coeff i (F.dual i) k : K)) * (F.coeff j k m : K) =
      x j * ((∑ i, (F.coeff i (F.dual i) k : K)) * (F.coeff j k m : K)) := fun k => by ring
  have e2 : ∀ k, (∑ i, (F.coeff i (F.dual i) k : K)) * x j * (F.coeff k j m : K) =
      x j * ((∑ i, (F.coeff i (F.dual i) k : K)) * (F.coeff k j m : K)) := fun k => by ring
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_congr rfl fun k _ => e2 k,
    ← Finset.mul_sum, ← Finset.mul_sum, h]

theorem idem_coord (χ : FusionChar F (K := K)) (E : Summand1D F χ) (j : I) :
    E.idem (F.dual j) = χ.val j * fTrace F E.idem := by
  have h := congrFun (E.absorb_left (fBasis j)) F.unit
  have h1 : fMul F (fBasis j) E.idem F.unit = E.idem (F.dual j) := by
    have t := trace_mul F (fBasis j) E.idem
    unfold fTrace at t
    rw [t, Finset.sum_eq_single (F.dual j)]
    · simp [fBasis, F.dual_dual]
    · intro k _ hk
      have : F.dual k ≠ j := fun e => hk (by rw [← e, F.dual_dual])
      simp [fBasis, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : charEval F χ (fBasis j) = χ.val j := by
    unfold charEval fBasis; simp
  rw [h1, h2] at h
  exact h

theorem codeg (χ : FusionChar F (K := K)) (E : Summand1D F χ) :
    formalCodegree1 F E = ∑ i : I, χ.val i * χ.val (F.dual i) := by
  have h := E.eval_eq_one
  unfold charEval at h
  rw [← Fintype.sum_equiv (Function.Involutive.toPerm F.dual F.dual_dual)
    (fun i => E.idem (F.dual i) * χ.val (F.dual i)) (fun i => E.idem i * χ.val i)
    (fun i => rfl)] at h
  simp only [idem_coord] at h
  have h3 : fTrace F E.idem * ∑ i, χ.val i * χ.val (F.dual i) = 1 := by
    rw [Finset.mul_sum, ← h]; exact Finset.sum_congr rfl fun i _ => by ring
  have hne := E.trace_ne_zero
  unfold formalCodegree1
  rw [inv_eq_one_div, div_eq_iff hne]
  linear_combination -h3

variable {d : ℕ} (B : MatrixBlock F d (K := K))

theorem rho_zero : B.rho (fun _ => 0) = 0 := by
  have h := B.rho_smul 0 (fun _ => 0)
  have e : fSmul (0 : K) (fun _ : I => (0 : K)) = fun _ => 0 := by funext k; simp [fSmul]
  rw [e, zero_smul] at h; exact h

theorem rho_sum {ι : Type*} (s : Finset ι) (g : ι → I → K) :
    B.rho (fun k => ∑ i ∈ s, g i k) = ∑ i ∈ s, B.rho (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rho_zero F B
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (B.rho_add (g a) (fun k => ∑ i ∈ s, g i k)).trans (by rw [ih])

theorem rho_expand (c : I → K) : B.rho c = ∑ i, c i • B.rho (fBasis i) := by
  have e : c = fun k => ∑ i, fSmul (c i) (fBasis i) k := by
    funext k; simp [fSmul, fBasis]
  rw [congrArg B.rho e, rho_sum F B]; simp only [B.rho_smul]

theorem sig_coord (X : Matrix (Fin d) (Fin d) K) (i : I) :
    B.codegree * B.sigma X i = Matrix.trace (B.rho (fBasis (F.dual i)) * X) := by
  have h := B.trace_formula (fMul F (fBasis (F.dual i)) (B.sigma X))
  rw [B.rho_mul, B.rho_sigma] at h
  rw [← h]; congr 1
  rw [trace_mul]
  simp only [basis_mul_left]
  have hy := congrFun (B.sigma_idem X) i
  refine hy.symm.trans ?_
  show ∑ j, ∑ k, B.sigma X j * B.idem k * (F.coeff j k i : K) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rot F (F.dual i) j (F.dual k), F.dual_dual, F.dual_dual]; ring

/-- matrix unit with a one in position `(a, e)` -/
def mu (K : Type*) [Field K] {d : ℕ} (a e : Fin d) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun p q => if p = a then (if q = e then 1 else 0) else 0

theorem mu_apply {d : ℕ} (a e p q : Fin d) :
    mu K a e p q = if p = a then (if q = e then 1 else 0) else 0 := rfl

theorem tr_single (P : Matrix (Fin d) (Fin d) K) (a e : Fin d) :
    Matrix.trace (P * mu K a e) = P e a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, mu_apply]
  rw [Finset.sum_eq_single e]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro p _ hp
    apply Finset.sum_eq_zero; intro q _
    by_cases hq : q = a <;> simp [hq, hp]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem block : B.rho (fCasimir F) = ((d : K) * B.codegree) • (1 : Matrix (Fin d) (Fin d) K) := by
  have hC : (fCasimir F : I → K) = fun k => ∑ i, fMul F (fBasis i) (fBasis (F.dual i)) k := rfl
  rw [hC, rho_sum F B]
  simp only [B.rho_mul]
  have key : ∀ (X : Matrix (Fin d) (Fin d) K), B.codegree • X =
      ∑ i, Matrix.trace (B.rho (fBasis (F.dual i)) * X) • B.rho (fBasis i) := by
    intro X
    have t := rho_expand F B (B.sigma X)
    rw [B.rho_sigma] at t
    calc B.codegree • X = B.codegree • ∑ i, B.sigma X i • B.rho (fBasis i) :=
          congrArg (fun M => B.codegree • M) t
      _ = _ := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, sig_coord]
  ext c a
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have he : ∀ e : Fin d, ∑ i, B.rho (fBasis i) c e * B.rho (fBasis (F.dual i)) e a =
      B.codegree * (if c = a then 1 else 0) := by
    intro e
    have h := congrFun (congrFun (key (mu K a e)) c) e
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tr_single, mu_apply] at h
    rw [show (∑ i, B.rho (fBasis i) c e * B.rho (fBasis (F.dual i)) e a) =
      ∑ i, B.rho (fBasis (F.dual i)) e a * B.rho (fBasis i) c e from
      Finset.sum_congr rfl fun i _ => mul_comm _ _, ← h]
    simp
  rw [Finset.sum_congr rfl fun e _ => he e]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end

theorem grp (G : Type*) [Group G] [Fintype G] [DecidableEq G] (K : Type*) [Field K] :
    fCasimir (groupFusionDatum G) = fSmul (Fintype.card G : K) (fBasis (1 : G)) := by
  funext k
  rw [cas_apply]
  simp only [groupFusionDatum, fSmul, fBasis, mul_inv_cancel]
  by_cases hk : k = 1
  · subst hk; simp
  · have : ¬ (1 : G) = k := fun e => hk e.symm
    simp [hk, this]

end OMA.P_mo_402953

open OMA.S_mo_402953 OMA.P_mo_402953 in
/-- Frobenius rotation of structure constants gives Casimir centrality; dual-basis expansion plus the trace formula gives the 1D codegree and the matrix-block identity. -/
theorem OMA.solution : type_of% @OMA.S_mo_402953.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro I _ _ F K _ x; exact central F x
  · intro I _ _ F K _ χ E; exact codeg F χ E
  · intro I _ _ F χ E hpiv
    refine ⟨Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
      ⟨F.unit, Finset.mem_univ _, by rw [χ.unit_eq]; simp⟩, ?_⟩
    rw [codeg F χ E]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpiv, Complex.star_def, Complex.mul_conj]
  · intro I _ _ F K _ d B; exact block F B
  · intro G _ _ _ K _ _
    exact ⟨grp G K, by simp [formalCodegree1, fTrace, trivialGroupSummand]⟩
