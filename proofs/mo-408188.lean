import OMAStatements.S_mo_408188
import Mathlib

namespace OMA.P_mo_408188
open OMA.S_mo_408188

theorem arch (r1 r2 n : ℕ) :
    ((r1 + 2 * r2 : ℕ) : ℤ) - (archInvDim r1 r2 n : ℤ) = (borelRank r1 r2 n : ℤ) := by
  unfold archInvDim borelRank
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> ring

theorem key {r1 r2 : ℕ} (S : QLTateSystem r1 r2) (n : ℕ) (hn : 2 ≤ n) :
    (S.kRank (2 * n - 1) : ℤ) = S.hEt 2 n + borelRank r1 r2 n ∧
      S.kRank (2 * n - 2) = S.hEt 2 n := by
  have h1 := S.ql_odd n hn
  have h2 := S.ql_even n hn
  have h0 := S.h0_vanish n hn
  have ht := S.tate_euler n hn
  have ha := arch r1 r2 n
  refine ⟨?_, h2⟩
  rw [h1]
  rw [h0] at ht
  push_cast at ht ha ⊢
  linarith

def mk (r1 r2 : ℕ) (δ : ℕ → ℕ) : QLTateSystem r1 r2 where
  kRank j := if j % 2 = 1 then borelRank r1 r2 ((j + 1) / 2) + δ ((j + 1) / 2) else δ ((j + 2) / 2)
  hEt k n := if k = 0 then 0 else if k = 1 then borelRank r1 r2 n + δ n else δ n
  ql_odd n hn := by
    have e1 : (2 * n - 1) % 2 = 1 := by omega
    have e2 : (2 * n - 1 + 1) / 2 = n := by omega
    simp [e1, e2]
  ql_even n hn := by
    have e1 : (2 * n - 2) % 2 = 0 := by omega
    have e2 : (2 * n - 2 + 2) / 2 = n := by omega
    simp [e1, e2]
  h0_vanish n _ := by simp
  tate_euler n _ := by
    have ha := arch r1 r2 n
    simp only [if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    push_cast at ha ⊢
    linarith

theorem coinv {K : Type*} [Field K] (f : Polynomial K) (a : K) :
    CoinvTrivial f a ↔ f.eval a ≠ 0 := by
  constructor
  · rintro ⟨u, v, h⟩ hf
    have := congrArg (Polynomial.eval a) h
    simp [hf] at this
  · intro hc
    have h := Polynomial.modByMonic_add_div f (Polynomial.X - Polynomial.C a)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
    have hC : Polynomial.C (f.eval a)⁻¹ * Polynomial.C (f.eval a) = 1 := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
    refine ⟨Polynomial.C (f.eval a)⁻¹, -(Polynomial.C (f.eval a)⁻¹ * (f /ₘ (Polynomial.X - Polynomial.C a))), ?_⟩
    linear_combination (-Polynomial.C (f.eval a)⁻¹) * h + hC

end OMA.P_mo_408188

/-- Pure bookkeeping: Tate's Euler characteristic with H⁰ = 0 gives h¹ - h² = Borel rank; explicit
systems realize any H² defect; Bezout via division by X - a; bad set = preimage of the roots of f. -/
theorem OMA.solution : type_of% @OMA.S_mo_408188.main := by
  open OMA.S_mo_408188 OMA.P_mo_408188 in
  refine ⟨arch, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r1 r2 S n hn
    obtain ⟨h1, h2⟩ := key S n hn
    refine ⟨by rw [h1, h2]; ring, by omega, ?_⟩
    constructor
    · rintro ⟨ha, -⟩; omega
    · intro h; refine ⟨by omega, by omega⟩
  · intro S
    refine ⟨fun m hm => ?_, fun hz i hi => ?_⟩
    · obtain ⟨h1, -⟩ := key S (2 * m + 1) (by omega)
      have e : 2 * (2 * m + 1) - 1 = 4 * m + 1 := by omega
      have hb : borelRank 1 0 (2 * m + 1) = 1 := by simp [borelRank]
      rw [e, hb] at h1
      omega
    · rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨-, h2⟩ := key S (j + 1) (by omega)
        have e : 2 * (j + 1) - 2 = j + j := by omega
        rw [e, hz _ (by omega)] at h2
        rw [h2]; split_ifs <;> omega
      · obtain ⟨h1, -⟩ := key S (j + 1) (by omega)
        have e : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        rw [e, hz _ (by omega)] at h1
        unfold borelRank at h1
        rcases Nat.mod_two_eq_zero_or_one j with hj | hj
        · have h4 : (2 * j + 1) % 4 = 1 := by omega
          have h5 : (j + 1) % 2 = 1 := by omega
          simp [h4, h5] at h1 ⊢; omega
        · have h4 : (2 * j + 1) % 4 ≠ 1 := by omega
          have h5 : (j + 1) % 2 ≠ 1 := by omega
          simp [h4, h5] at h1 ⊢; omega
  · intro r1 r2 δ
    refine ⟨mk r1 r2 δ, fun n hn => ⟨by simp [mk], ?_, ?_⟩⟩
    · have e1 : (2 * n - 2) % 2 = 0 := by omega
      have e2 : (2 * n - 2 + 2) / 2 = n := by omega
      simp only [mk]; rw [if_neg (by omega), e2]
    · have e1 : (2 * n - 1) % 2 = 1 := by omega
      have e2 : (2 * n - 1 + 1) / 2 = n := by omega
      simp only [mk]; rw [if_pos e1, e2]
  · exact ⟨mk 1 0 (fun _ => 1), by simp [mk], by simp [mk, borelRank]⟩
  · intro K _ f a
    exact coinv f a
  · intro K _ r1 r2 f κ S hf hκ hS
    classical
    refine ⟨f.roots.toFinset.image (Function.invFun κ), ?_, ?_⟩
    · calc _ ≤ f.roots.toFinset.card := Finset.card_image_le
        _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' f
    · intro n hn hbad
      have hne : f.eval (κ n) ≠ 0 := by
        intro h0
        apply hbad
        refine Finset.mem_image.2 ⟨κ n, ?_, Function.leftInverse_invFun hκ n⟩
        simp [Multiset.mem_toFinset, Polynomial.mem_roots hf, h0]
      have h2 := hS n hn ((coinv f (κ n)).2 hne)
      obtain ⟨h1, h2'⟩ := key S n hn
      refine ⟨by omega, by omega⟩
