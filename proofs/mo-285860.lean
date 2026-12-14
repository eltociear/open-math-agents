import OMAStatements.S_mo_285860
import Mathlib

namespace OMA.P_mo_285860

open OMA.S_mo_285860

variable (n : ℕ) (k : Type) [Field k]

theorem gl_eq : glSplitCasimir n k = swapOp2 n k := by
  funext T p
  simp only [glSplitCasimir, tensorAct, matUnit, swapOp2]
  calc _ = ∑ b : Fin n, ∑ a' : Fin n, ∑ b' : Fin n,
        (if p.1 = p.1 ∧ a' = b then (1 : k) else 0) *
          (if p.2 = b ∧ b' = p.1 then 1 else 0) * T (a', b') :=
        Finset.sum_eq_single_of_mem p.1 (Finset.mem_univ _)
          (fun a _ ha => by simp [Ne.symm ha])
    _ = ∑ a' : Fin n, ∑ b' : Fin n,
        (if p.1 = p.1 ∧ a' = p.2 then (1 : k) else 0) *
          (if p.2 = p.2 ∧ b' = p.1 then 1 else 0) * T (a', b') :=
        Finset.sum_eq_single_of_mem p.2 (Finset.mem_univ _)
          (fun b _ hb => by simp [Ne.symm hb])
    _ = ∑ b' : Fin n,
        (if p.1 = p.1 ∧ p.2 = p.2 then (1 : k) else 0) *
          (if p.2 = p.2 ∧ b' = p.1 then 1 else 0) * T (p.2, b') :=
        Finset.sum_eq_single_of_mem p.2 (Finset.mem_univ _)
          (fun a' _ ha' => by simp [ha'])
    _ = (if p.1 = p.1 ∧ p.2 = p.2 then (1 : k) else 0) *
          (if p.2 = p.2 ∧ p.1 = p.1 then 1 else 0) * T (p.2, p.1) :=
        Finset.sum_eq_single_of_mem p.1 (Finset.mem_univ _)
          (fun b' _ hb' => by simp [hb'])
    _ = T (p.2, p.1) := by simp

theorem sl_eq : slSplitCasimir n k =
    op2Sub (swapOp2 n k) (op2Smul ((n : k)⁻¹) (idOp2 n k)) := by
  rw [slSplitCasimir, gl_eq]

theorem sl_apply (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    slSplitCasimir n k T p = T (p.2, p.1) - (n : k)⁻¹ * T p := by
  rw [sl_eq]; rfl

theorem yangR_apply (u : k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    yangR n k u T p = T p + u⁻¹ * T (p.2, p.1) := by
  simp only [yangR, op2Add, op2Smul, idOp2, sl_apply]; ring

theorem yangRPoly_apply (u : k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    yangRPoly n k u T p = u * T p + T (p.2, p.1) := by
  simp only [yangRPoly, op2Add, op2Smul, idOp2, sl_apply]; ring

theorem classicalR_apply (u : k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    classicalR n k u T p = u⁻¹ * (T (p.2, p.1) - (n : k)⁻¹ * T p) := by
  simp only [classicalR, op2Smul, sl_apply]

theorem diag_eq (X : Mat n k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    diagAct X T p = ∑ a : Fin n, (X p.1 a * T (a, p.2) + X p.2 a * T (p.1, a)) := by
  simp only [diagAct, op2Add, tensorAct, matId]
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single_of_mem p.2 (Finset.mem_univ _)
      (fun b _ hb => by simp [Ne.symm hb])]
    simp
  · rw [Finset.sum_eq_single_of_mem p.1 (Finset.mem_univ _)
      (fun a _ ha => by simp [Ne.symm ha])]
    simp

theorem quad (hn : (n : k) ≠ 0) (i j : Fin n) :
    slQuadCasimir n k i j = (((n : k) * (n : k) - 1) * (n : k)⁻¹) * matId n k i j := by
  have h1 : ∀ a b : Fin n, matMul (matUnit k a b) (matUnit k b a) i j =
      if i = a ∧ j = a then 1 else 0 := by
    intro a b
    simp only [matMul, matUnit]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun l _ hl => by simp [hl])]
    by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj]
  have h2 : ∑ a : Fin n, (if i = a ∧ j = a then (1 : k) else 0) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      exact Finset.sum_eq_zero (fun a _ => if_neg (fun h => hij (h.1.trans h.2.symm)))
  simp only [slQuadCasimir, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, matId]
  rw [← Finset.mul_sum, h2]
  by_cases hij : i = j
  · rw [if_pos hij]; field_simp
  · rw [if_neg hij]; simp

theorem comm_sl (X : Mat n k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    op2Comm (slSplitCasimir n k) (diagAct X) T p = 0 := by
  simp only [op2Comm, sl_apply, diag_eq]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero (fun a _ => by ring)

theorem comm_yang (u : k) (X : Mat n k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    op2Comm (yangR n k u) (diagAct X) T p = 0 := by
  simp only [op2Comm, yangR_apply, diag_eq]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero (fun a _ => by ring)

theorem yang_forms (u : k) :
    yangR n k u = op2Add (idOp2 n k) (op2Smul u⁻¹ (swapOp2 n k)) ∧
    yangRPoly n k u = op2Add (op2Smul u (idOp2 n k)) (swapOp2 n k) := by
  constructor
  · funext T p; rw [yangR_apply]; rfl
  · funext T p; rw [yangRPoly_apply]; rfl

theorem ybe_poly (u v : k) (T : Fin n × Fin n × Fin n → k) (p : Fin n × Fin n × Fin n) :
    embed12 (yangRPoly n k (u - v))
        (embed13 (yangRPoly n k u) (embed23 (yangRPoly n k v) T)) p =
      embed23 (yangRPoly n k v)
        (embed13 (yangRPoly n k u) (embed12 (yangRPoly n k (u - v)) T)) p := by
  simp only [embed12, embed13, embed23, yangRPoly_apply]
  ring

theorem ybe (u v : k) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (T : Fin n × Fin n × Fin n → k) (p : Fin n × Fin n × Fin n) :
    embed12 (yangR n k (u - v))
        (embed13 (yangR n k u) (embed23 (yangR n k v) T)) p =
      embed23 (yangR n k v)
        (embed13 (yangR n k u) (embed12 (yangR n k (u - v)) T)) p := by
  have huv' : u - v ≠ 0 := sub_ne_zero.2 huv
  simp only [embed12, embed13, embed23, yangR_apply]
  field_simp
  ring

theorem unitarity (u : k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    yangR n k u (yangR n k (-u) T) p = (1 - u⁻¹ * u⁻¹) * T p := by
  simp only [yangR_apply, inv_neg, Prod.mk.eta]
  ring

theorem cas3 (T : Fin n × Fin n × Fin n → k) (p : Fin n × Fin n × Fin n) :
    op3Comm (embed12 (slSplitCasimir n k))
        (op3Add (embed13 (slSplitCasimir n k)) (embed23 (slSplitCasimir n k))) T p = 0 ∧
    op3Comm (op3Add (embed12 (slSplitCasimir n k)) (embed13 (slSplitCasimir n k)))
        (embed23 (slSplitCasimir n k)) T p = 0 := by
  constructor
  · simp only [op3Comm, op3Add, embed12, embed13, embed23, sl_apply]
    ring
  · simp only [op3Comm, op3Add, embed12, embed13, embed23, sl_apply]
    ring

theorem cybe (u v : k) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (T : Fin n × Fin n × Fin n → k) (p : Fin n × Fin n × Fin n) :
    op3Comm (embed12 (classicalR n k (u - v))) (embed13 (classicalR n k u)) T p +
    op3Comm (embed12 (classicalR n k (u - v))) (embed23 (classicalR n k v)) T p +
    op3Comm (embed13 (classicalR n k u)) (embed23 (classicalR n k v)) T p = 0 := by
  have huv' : u - v ≠ 0 := sub_ne_zero.2 huv
  simp only [op3Comm, embed12, embed13, embed23, classicalR_apply]
  generalize (n : k)⁻¹ = c
  field_simp
  ring

theorem chev_split (h2 : (2 : k) ≠ 0) : sl2ChevalleySplitCasimir k = slSplitCasimir 2 k := by
  funext T p
  rw [sl_apply]
  obtain ⟨i, j⟩ := p
  simp only [sl2ChevalleySplitCasimir, op2Add, op2Smul, tensorAct, sl2E, sl2F, sl2H, matUnit,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

theorem chev_quad (h2 : (2 : k) ≠ 0) (i j : Fin 2) :
    sl2ChevalleyQuadCasimir k i j = ((3 : k) * (2 : k)⁻¹) * matId 2 k i j := by
  simp only [sl2ChevalleyQuadCasimir, matMul, sl2E, sl2F, sl2H, matUnit, matId,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

end OMA.P_mo_285860

open OMA.S_mo_285860 OMA.P_mo_285860 in
/-- The gl split Casimir is the tensor swap, so every operator is an explicit combination of identity and swap; all identities (Yang-Baxter, unitarity, classical YBE, Casimir commutation) then reduce pointwise to ring identities. -/
theorem OMA.solution : type_of% @OMA.S_mo_285860.main := by
  refine ⟨fun n k _ => ⟨gl_eq n k, sl_eq n k, quad n k, comm_sl n k, comm_yang n k,
    yang_forms n k, ybe_poly n k, ybe n k, unitarity n k, cas3 n k, cybe n k⟩,
    fun k _ h2 => ⟨chev_split k h2, chev_quad k h2⟩⟩
