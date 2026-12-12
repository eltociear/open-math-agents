import OMAStatements.S_mo_19103
import Mathlib
/-- Conjugation and trace cyclicity for the supertrace parts; for the Koszul operators the terms (i,j),(j,i) cancel pairwise because inserting or erasing a smaller index shifts the sign count by one, the diagonal terms give (sum phi_i v_i) omega, and the character is prod (1 - u_i) by expanding the product. -/
theorem OMA.solution : type_of% @OMA.S_mo_19103.main := by
  open OMA.S_mo_19103 in
  focus
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro R _ r F a b h1 h2
      have conj : ∀ (F : Matrix (Fin r) (Fin r) R) (n : ℕ), (b * F * a) ^ n = b * F ^ n * a := by
        intro F n
        induction n with
        | zero => simp [h2]
        | succ n ih =>
          rw [pow_succ, ih, pow_succ]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc a b, h1, Matrix.one_mul]
      intro n
      refine ⟨conj F n, ?_⟩
      rw [show -(b * F * a) = b * (-F) * a by simp [Matrix.mul_neg, Matrix.neg_mul], conj,
        Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one, sub_self]
    · intro R _ r
      refine ⟨fun P₁ S₁ P₂ S₂ => ?_, fun Q₁ R₁ Q₂ R₂ => ?_, fun a b => ⟨?_, fun n hn => ?_⟩⟩
      · simp only [superTrace, blockMul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
        rw [Matrix.trace_mul_comm P₁, Matrix.trace_mul_comm S₁]; ring
      · simp only [superTrace, blockMul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
        rw [Matrix.trace_mul_comm R₁, Matrix.trace_mul_comm R₂]; ring
      · simp [blockMul]
      · have hk : ∀ k, (b * a) ^ (k + 1) = b * (a * b) ^ k * a := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, ih, pow_succ]
            simp only [Matrix.mul_assoc]
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp only [superTrace]
        rw [hk, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_succ, sub_self]
    · intro R _ m v φ ω
      classical
      -- sign count lemmas
      have cE1 : ∀ (S : Finset (Fin m)) (i j : Fin m), i ∈ S → i < j →
          ((S.erase i).filter (· < j)).card + 1 = (S.filter (· < j)).card := by
        intro S i j hi hij
        rw [Finset.filter_erase, Finset.card_erase_of_mem (by simp [hi, hij])]
        have : 0 < (S.filter (· < j)).card := Finset.card_pos.2 ⟨i, by simp [hi, hij]⟩
        omega
      have cE2 : ∀ (S : Finset (Fin m)) (i j : Fin m), j < i →
          ((S.erase i).filter (· < j)).card = (S.filter (· < j)).card := by
        intro S i j hij
        rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
        simp only [Finset.mem_filter, not_and, not_lt]
        intro _; exact hij.le
      have cI1 : ∀ (S : Finset (Fin m)) (i j : Fin m), i ∉ S → i < j →
          ((insert i S).filter (· < j)).card = (S.filter (· < j)).card + 1 := by
        intro S i j hi hij
        rw [Finset.filter_insert, if_pos hij, Finset.card_insert_of_notMem (by simp [hi])]
      have cI2 : ∀ (S : Finset (Fin m)) (i j : Fin m), j < i →
          ((insert i S).filter (· < j)).card = (S.filter (· < j)).card := by
        intro S i j hij
        rw [Finset.filter_insert, if_neg (not_lt.2 hij.le)]
      have cEs : ∀ (S : Finset (Fin m)) (i : Fin m),
          ((S.erase i).filter (· < i)).card = (S.filter (· < i)).card := by
        intro S i
        rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
        simp
      have cIs : ∀ (S : Finset (Fin m)) (i : Fin m),
          ((insert i S).filter (· < i)).card = (S.filter (· < i)).card := by
        intro S i
        rw [Finset.filter_insert, if_neg (lt_irrefl i)]
      have W2 : ∀ (ω : Finset (Fin m) → R) (S : Finset (Fin m)),
          extWedge v (extWedge v ω) S = 0 := by
        intro ω S
        unfold extWedge
        simp only [Finset.mul_sum]
        rw [Finset.sum_sigma']
        refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨i, j⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_erase] at hx
          obtain ⟨hi, hji, hj⟩ := hx
          rcases lt_or_gt_of_ne hji with h | h
          · rw [← cE1 S j i hj h, cE2 S i j h, Finset.erase_right_comm (a := i)]; ring
          · rw [← cE1 S i j hi h, cE2 S j i h, Finset.erase_right_comm (a := i)]; ring
        · rintro ⟨i, j⟩ hx _ h
          simp only [Finset.mem_sigma, Finset.mem_erase] at hx
          exact hx.2.1 (congrArg Sigma.fst h)
        · rintro ⟨i, j⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
          exact ⟨hx.2.2, Ne.symm hx.2.1, hx.1⟩
        · intro _ _; rfl
      have C2 : ∀ (ω : Finset (Fin m) → R) (S : Finset (Fin m)),
          extContract φ (extContract φ ω) S = 0 := by
        intro ω S
        unfold extContract
        simp only [Finset.mul_sum]
        rw [Finset.sum_sigma']
        refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨i, j⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, not_or] at hx
          obtain ⟨hi, hji, hj⟩ := hx
          rcases lt_or_gt_of_ne hji with h | h
          · rw [cI1 S j i hj h, cI2 S i j h, Finset.insert_comm j i]; ring
          · rw [cI1 S i j hi h, cI2 S j i h, Finset.insert_comm j i]; ring
        · rintro ⟨i, j⟩ hx _ h
          simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, not_or] at hx
          exact hx.2.1 (congrArg Sigma.fst h)
        · rintro ⟨i, j⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, not_or] at hx ⊢
          exact ⟨hx.2.2, Ne.symm hx.2.1, hx.1⟩
        · intro _ _; rfl
      have linW : ∀ (ω₁ ω₂ : Finset (Fin m) → R) S,
          extWedge v (fun T => ω₁ T + ω₂ T) S = extWedge v ω₁ S + extWedge v ω₂ S := by
        intro ω₁ ω₂ S; unfold extWedge; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have linC : ∀ (ω₁ ω₂ : Finset (Fin m) → R) S,
          extContract φ (fun T => ω₁ T + ω₂ T) S = extContract φ ω₁ S + extContract φ ω₂ S := by
        intro ω₁ ω₂ S; unfold extContract; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      refine ⟨W2 ω, C2 ω, fun S => ?_, fun hodd T hT => ?_, fun hev T hT => ?_⟩
      · have hK : koszulOp v φ ω = fun T => extWedge v ω T + extContract φ ω T := rfl
        rw [koszulOp, hK, linW, linC, W2, C2, zero_add, add_zero]
        -- W (C ω) S + C (W ω) S
        have hWC : extWedge v (extContract φ ω) S =
            ∑ i ∈ S, v i * φ i * ω S + ∑ i ∈ S, ∑ j ∈ Finset.univ \ S,
              (-1 : R) ^ (S.filter (· < i)).card * v i *
              ((-1 : R) ^ ((S.erase i).filter (· < j)).card * φ j * ω (insert j (S.erase i))) := by
          unfold extWedge extContract
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hset : Finset.univ \ S.erase i = insert i (Finset.univ \ S) := by
            ext j; by_cases h : j = i <;> simp [h, hi]
          rw [hset, Finset.sum_insert (by simp [hi]), Finset.insert_erase hi, cEs, mul_add]
          congr 1
          have : ((-1 : R) ^ (S.filter (· < i)).card) * (-1) ^ (S.filter (· < i)).card = 1 := by
            rw [← mul_pow]; simp
          linear_combination (v i * φ i * ω S) * this
          rw [Finset.mul_sum]
        have hCW : extContract φ (extWedge v ω) S =
            ∑ j ∈ Finset.univ \ S, φ j * v j * ω S + ∑ j ∈ Finset.univ \ S, ∑ i ∈ S,
              (-1 : R) ^ (S.filter (· < j)).card * φ j *
              ((-1 : R) ^ ((insert j S).filter (· < i)).card * v i * ω ((insert j S).erase i)) := by
          unfold extWedge extContract
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjS : j ∉ S := by simpa using hj
          dsimp only
          rw [Finset.sum_insert hjS, Finset.erase_insert hjS, cIs, mul_add]
          congr 1
          have : ((-1 : R) ^ (S.filter (· < j)).card) * (-1) ^ (S.filter (· < j)).card = 1 := by
            rw [← mul_pow]; simp
          linear_combination (φ j * v j * ω S) * this
          rw [Finset.mul_sum]
        have hcross : (∑ i ∈ S, ∑ j ∈ Finset.univ \ S,
              (-1 : R) ^ (S.filter (· < i)).card * v i *
              ((-1 : R) ^ ((S.erase i).filter (· < j)).card * φ j * ω (insert j (S.erase i)))) +
            (∑ j ∈ Finset.univ \ S, ∑ i ∈ S,
              (-1 : R) ^ (S.filter (· < j)).card * φ j *
              ((-1 : R) ^ ((insert j S).filter (· < i)).card * v i * ω ((insert j S).erase i))) = 0 := by
          rw [Finset.sum_comm (s := Finset.univ \ S), ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjS : j ∉ S := by simpa using hj
          have hji : j ≠ i := fun h => hjS (h ▸ hi)
          rw [Finset.erase_insert_of_ne hji]
          rcases lt_or_gt_of_ne hji with h | h
          · rw [cE2 S i j h, cI1 S j i hjS h]; ring
          · rw [← cE1 S i j hi h, cI2 S j i h]; ring
        rw [hWC, hCW, show ∀ a b c d : R, a + b + (c + d) = (a + c) + (b + d) from
          fun a b c d => by ring, hcross, add_zero, ← Finset.compl_eq_univ_sdiff,
          ← Finset.sum_add_sum_compl S (fun i => φ i * v i), add_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
      · unfold koszulOp extWedge extContract
        rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
        · intro i hi
          have hiT : i ∉ T := by simpa using hi
          rw [hodd _ (by rw [Finset.card_insert_of_notMem hiT]; omega), mul_zero]
        · intro i hi
          have := Finset.card_erase_of_mem hi
          have : 0 < T.card := Finset.card_pos.2 ⟨i, hi⟩
          rw [hodd _ (by rw [Finset.card_erase_of_mem hi]; omega), mul_zero]
      · unfold koszulOp extWedge extContract
        rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
        · intro i hi
          have hiT : i ∉ T := by simpa using hi
          rw [hev _ (by rw [Finset.card_insert_of_notMem hiT]; omega), mul_zero]
        · intro i hi
          have : 0 < T.card := Finset.card_pos.2 ⟨i, hi⟩
          rw [hev _ (by rw [Finset.card_erase_of_mem hi]; omega), mul_zero]
    · intro R _ m u
      classical
      have h1 : koszulCh u = ∏ i : Fin m, (1 - u i) := by
        unfold koszulCh
        rw [show (∏ i : Fin m, (1 - u i)) = ∏ i : Fin m, ((-u i) + 1) from
          Finset.prod_congr rfl fun _ _ => by ring, Finset.prod_add, Finset.powerset_univ]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_const_one, mul_one,
          show (∏ i ∈ S, -u i) = ∏ i ∈ S, ((-1) * u i) from
            Finset.prod_congr rfl fun _ _ => by ring, Finset.prod_mul_distrib, Finset.prod_const]
      refine ⟨h1, fun x t hxt => ?_⟩
      rw [h1, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hxt i
