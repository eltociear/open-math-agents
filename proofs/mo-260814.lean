import OMAStatements.S_mo_260814
namespace OMA.P_mo_260814

instance fact5 : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem modcases : ∀ a, a < 5 → 0 < a → ∀ i j : Fin 5, i ≠ j → a * i.val % 5 ≠ a * j.val % 5 := by
  decide

theorem hom_zero (f : ZMod 5 →+ PadicInt 5) : f = 0 := by
  have h1 : f 1 = 0 := by
    have h : (5:ℕ) • f 1 = 0 := by
      rw [← map_nsmul]
      have : (5:ℕ) • (1 : ZMod 5) = 0 := by decide
      rw [this, map_zero]
    rw [nsmul_eq_mul] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (by norm_num)
    · exact h
  ext x
  have hx : x = x.val • (1 : ZMod 5) := by
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hx, map_nsmul, h1, smul_zero]
  rfl

end OMA.P_mo_260814

/-- Pick a primitive 5th root; a point of Y has two nonzero coordinates so no nontrivial power fixes it; U = 0 forces p to act injectively on C, and W(k) elements are p^m times units; Hom(Z/5, Z_5) = 0 makes β injective so β(id) is nonzero 5-torsion. -/
theorem OMA.solution : type_of% @OMA.S_mo_260814.main := by
  intro p _ k _ _ _ _ _
  refine ⟨?_, ?_⟩
  · obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k 5
    refine ⟨ζ, hζ, fun x hx => ?_⟩
    obtain ⟨hx0, hsum⟩ := hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    simp only [Pi.zero_apply] at hi
    refine ⟨⟨i, mul_ne_zero (NeZero.ne _) (pow_ne_zero _ hi)⟩, fun a ha0 ha5 => ⟨?_, ?_⟩⟩
    · rw [← hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ((ζ^a)^j.val * x j)^5 = (ζ^5)^(a*j.val) * x j ^ 5 := by ring
      rw [this, hζ.pow_eq_one, one_pow, one_mul]
    · rintro ⟨c, hc⟩
      obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ x j ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have : ∑ l, x l ^ 5 = x i ^ 5 :=
          Finset.sum_eq_single i (fun l _ hl => by rw [hcon l hl]; norm_num) (by simp)
        rw [hsum] at this
        exact hi (pow_eq_zero_iff (by norm_num) |>.mp this.symm)
      have ci := mul_right_cancel₀ hi (hc i)
      have cj := mul_right_cancel₀ hj (hc j)
      have heq : ζ ^ (a * j.val) = ζ ^ (a * i.val) := by
        rw [pow_mul, pow_mul, ci, cj]
      have hmod : ∀ n : ℕ, ζ ^ n = ζ ^ (n % 5) := by
        intro n
        conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      rw [hmod (a * j.val), hmod (a * i.val)] at heq
      have := hζ.pow_inj (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) heq
      exact OMA.P_mo_260814.modcases a ha5 ha0 j i hji this
  · intro U V _ _ _ _ _ pull tr C _ _ δ E _ red β htr hδ hred hβ
    have hU : ∀ u : U, u = 0 := by
      intro u
      have h := htr u
      rw [Subsingleton.elim (pull u) 0, map_zero] at h
      rcases smul_eq_zero.mp h.symm with h | h
      · exact absurd h (NeZero.ne _)
      · exact h
    have hp : ∀ x : C, (p : WittVector p k) • x = 0 → x = 0 := by
      intro x hx
      obtain ⟨u, rfl⟩ := (hδ x).mp hx
      rw [hU u, map_zero]
    have hpm : ∀ m : ℕ, ∀ x : C, ((p : WittVector p k) ^ m) • x = 0 → x = 0 := by
      intro m
      induction m with
      | zero => intro x hx; simpa using hx
      | succ m ih =>
        intro x hx
        rw [pow_succ, mul_smul] at hx
        exact hp x (ih _ hx)
    refine ⟨fun r hr x hx => ?_, ?_⟩
    · obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' r hr
      rw [mul_smul] at hx
      have hb := hpm m _ hx
      have : x = (↑b⁻¹ : WittVector p k) • ((b : WittVector p k) • x) := by
        rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      rw [this, hb, smul_zero]
    · have hinj : ∀ y, β y = 0 → y = 0 := by
        intro y hy
        obtain ⟨g, rfl⟩ := (hred y).mp hy
        rw [OMA.P_mo_260814.hom_zero g, map_zero]
      refine ⟨β (AddMonoidHom.id _), fun h => ?_, ?_⟩
      · have := congrArg (fun f => f 1) (hinj _ h)
        simp at this
      · rw [← map_nsmul]
        have : (5:ℕ) • AddMonoidHom.id (ZMod 5) = 0 := by
          refine AddMonoidHom.ext fun y => ?_
          show (5:ℕ) • y = 0
          rw [nsmul_eq_mul, show ((5:ℕ) : ZMod 5) = 0 from rfl, zero_mul]
        rw [this, map_zero]
