import OMAStatements.S_mo_117369
import Mathlib.GroupTheory.NoncommCoprod

namespace OMA.P_mo_117369

theorem neg_of_gen {J H X : Type} [AddCommGroup J] [Group H] [DistribMulAction H J] (a : X → J)
    (hcl : AddSubgroup.closure {t | ∃ p q, t = a p - a q} = ⊤) (k : H)
    (hk : ∀ p q, k • (a p - a q) = -(a p - a q)) : ∀ t : J, k • t = -t := by
  intro t
  have ht : t ∈ AddSubgroup.closure {t | ∃ p q, t = a p - a q} := hcl ▸ AddSubgroup.mem_top t
  induction ht using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨p, q, rfl⟩ := hx; exact hk p q
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add, hx, hy, neg_add]
  | neg x _ hx => rw [smul_neg, hx]

theorem sum_two {X J : Type} [AddCommGroup J] (a : X → J) (m : Multiset X) (p q : X)
    (hc : Multiset.card m = 2) (hm : ∀ x, x ∈ m ↔ x = p ∨ x = q) :
    (m.map a).sum = a p + a q := by
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp hc
  have hp := (hm p).2 (Or.inl rfl)
  have hq := (hm q).2 (Or.inr rfl)
  have hx := (hm x).1 (by simp)
  have hy := (hm y).1 (by simp)
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hp hq
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rcases hq with h | h <;> rw [← h] <;> simp
  · simp
  · simp [add_comm]
  · rcases hp with h | h <;> rw [h] <;> simp

end OMA.P_mo_117369

/-- Hyperellipticity iff i g = z (Abel sums + faithfulness), then build the isomorphisms; translations force B infinite. -/
theorem OMA.solution : type_of% @OMA.S_mo_117369.main := by
  intro X G J H F S _ _ _ _ _ _ _ a i z deg value fiber ha hcl hi hsurj hz1 hzneg hequiv hcard
    hmem habel hpair hdeg2
  classical
  have hA : (∃ g, i g = z) ↔ ∃ f, deg f = 2 := by
    constructor
    · rintro ⟨g, hg⟩
      have hsum : ∀ p q, a p + a (g • p) = a q + a (g • q) := by
        intro p q
        have h := hequiv g p q
        rw [hg, hzneg, neg_sub] at h
        have := (sub_eq_sub_iff_add_eq_add.mp h)
        rw [add_comm (a p)]
        exact this.symm
      obtain ⟨p⟩ := (inferInstance : Nonempty X)
      obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset ({p, g • p, g⁻¹ • p} : Finset X)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      obtain ⟨h1, h2, h3⟩ := hq
      have hpq : p ≠ q := fun h => h1 h.symm
      have hpgq : p ≠ g • q := fun h => h3 (by rw [h, inv_smul_smul])
      have hgpq : g • p ≠ q := fun h => h2 h.symm
      have hgg : g • p ≠ g • q := fun h => hpq (smul_left_cancel g h)
      obtain ⟨f, u, v, hu, -⟩ := hpair p (g • p) q (g • q) hpq hpgq hgpq hgg (hsum p q)
      refine ⟨f, ?_⟩
      rw [← hcard f u, hu]
      simp
    · rintro ⟨f, hf⟩
      obtain ⟨g, hg⟩ := hdeg2 f hf
      have hs : ∀ p, ((fiber f (value f p)).map a).sum = a p + a (g • p) := by
        intro p
        apply OMA.P_mo_117369.sum_two a _ p (g • p) (by rw [hcard f, hf])
        intro x
        rw [hmem, hg]
      refine ⟨g, ?_⟩
      have hk : ∀ p q, i g • (a p - a q) = -(a p - a q) := by
        intro p q
        rw [hequiv]
        have := (hs p).symm.trans ((habel f (value f p) (value f q)).trans (hs q))
        rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm (a q), add_comm (a (g • p)),
          add_comm (a (g • q))]
        exact this
      have := OMA.P_mo_117369.neg_of_gen a hcl (i g) hk
      exact eq_of_smul_eq_smul (fun t => by rw [this, hzneg])
  have hzz : z * z = 1 := eq_of_smul_eq_smul (fun t : J => by rw [mul_smul, hzneg, hzneg, one_smul, neg_neg])
  have hcen : ∀ h : H, h * z = z * h :=
    fun h => eq_of_smul_eq_smul (fun t : J => by rw [mul_smul, mul_smul, hzneg, hzneg, smul_neg])
  refine ⟨hA, ?_, ?_, ?_⟩
  · intro hy
    obtain ⟨g0, hg0⟩ := hA.2 hy
    have hb : Function.Bijective i := by
      refine ⟨hi, fun h => ?_⟩
      rcases hsurj h with ⟨g, hg | hg⟩
      · exact ⟨g, hg.symm⟩
      · exact ⟨g * g0, by rw [map_mul, hg0, hg]⟩
    exact ⟨MulEquiv.ofBijective i hb, fun g => rfl⟩
  · intro hn
    have hne : ¬ ∃ g, i g = z := fun h => hn (hA.1 h)
    have hm1 : (-1 : ℤˣ) ≠ 1 := by decide
    let s : ℤˣ →* H :=
      { toFun := fun u => if u = 1 then 1 else z
        map_one' := by simp
        map_mul' := by
          intro u v
          rcases Int.units_eq_one_or u with rfl | rfl <;>
            rcases Int.units_eq_one_or v with rfl | rfl <;> simp [hzz, hm1] }
    have s1 : s 1 = 1 := by simp [s]
    have s2 : s (-1) = z := by simp [s, hm1]
    let φ : G × ℤˣ →* H := MonoidHom.noncommCoprod i s (fun m n => by
      rcases Int.units_eq_one_or n with rfl | rfl
      · rw [s1]; exact Commute.one_right _
      · rw [s2]; exact hcen (i m))
    have hφ : ∀ g u, φ (g, u) = i g * s u := fun _ _ => rfl
    have hb : Function.Bijective φ := by
      constructor
      · rintro ⟨g1, u1⟩ ⟨g2, u2⟩ h
        rw [hφ, hφ] at h
        rcases Int.units_eq_one_or u1 with rfl | rfl <;>
          rcases Int.units_eq_one_or u2 with rfl | rfl
        · rw [s1, mul_one, mul_one] at h; rw [hi h]
        · rw [s1, s2, mul_one] at h
          exact absurd ⟨g2⁻¹ * g1, by rw [map_mul, h, map_inv, inv_mul_cancel_left]⟩ hne
        · rw [s1, s2, mul_one] at h
          exact absurd ⟨g1⁻¹ * g2, by rw [map_mul, ← h, map_inv, inv_mul_cancel_left]⟩ hne
        · rw [s2] at h; rw [hi (mul_right_cancel h)]
      · intro h
        rcases hsurj h with ⟨g, hg | hg⟩
        · exact ⟨(g, 1), by rw [hφ, s1, mul_one, hg]⟩
        · exact ⟨(g, -1), by rw [hφ, s2, hg]⟩
    refine ⟨MulEquiv.ofBijective φ hb, fun g => ?_, ?_⟩
    · show φ (g, 1) = i g
      rw [hφ, s1, mul_one]
    · show φ (1, -1) = z
      rw [hφ, s2, map_one, one_mul]
  · intro B _ _ hB
    have : Infinite J := Infinite.of_injective a ha
    choose b hb using hB
    refine Infinite.of_injective b (fun t1 t2 h => ?_)
    have e1 := hb t1 0
    have e2 := hb t2 0
    rw [h, e2] at e1
    simpa using e1.symm
