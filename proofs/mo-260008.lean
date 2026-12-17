import OMAStatements.S_mo_260008
import Mathlib

namespace OMA.P_mo_260008
open OMA.S_mo_260008

def Supp (N : Nat) (α : Nat → Bool) : Prop := ∀ i : Nat, N ≤ i → α i = false

theorem transfer (P Q : (Nat → Bool) → Prop) (N : Nat) (f g : (Nat → Bool) → (Nat → Bool))
    (h1 : ∀ α, P α → Q (f α) ∧ g (f α) = α) (h2 : ∀ β, Q β → P (g β) ∧ f (g β) = β)
    (hQ : HasCard Q N) : HasCard P N := by
  obtain ⟨enc, dec, he, hd⟩ := hQ
  refine ⟨fun α => enc (f α), fun m => g (dec m), fun α hα => ?_, fun m hm => ?_⟩
  · obtain ⟨hq, hgf⟩ := h1 α hα
    obtain ⟨hlt, hde⟩ := he _ hq
    exact ⟨hlt, show g (dec (enc (f α))) = α by rw [hde, hgf]⟩
  · obtain ⟨hq, hed⟩ := hd m hm
    obtain ⟨hp, hfg⟩ := h2 _ hq
    exact ⟨hp, show enc (f (g (dec m))) = m by rw [hfg, hed]⟩

def cons (x : Bool) (β : Nat → Bool) : Nat → Bool := fun i => if i = 0 then x else β (i - 1)

theorem suppCard (N : Nat) : HasCard (Supp N) (2 ^ N) := by
  induction N with
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => false, fun α hα => ⟨by simp, ?_⟩, fun m hm => ⟨fun _ _ => rfl, ?_⟩⟩
    · funext i; exact (hα i (Nat.zero_le _)).symm
    · simp at hm ⊢; omega
  | succ N ih =>
    obtain ⟨enc, dec, he, hd⟩ := ih
    refine ⟨fun α => (if α 0 then 1 else 0) + 2 * enc (fun i => α (i + 1)),
      fun m => cons (m % 2 == 1) (dec (m / 2)), fun α hα => ?_, fun m hm => ?_⟩
    · have hs : Supp N (fun i => α (i + 1)) := fun i hi => hα (i + 1) (by omega)
      obtain ⟨hlt, hde⟩ := he _ hs
      beta_reduce
      refine ⟨?_, ?_⟩
      · rw [pow_succ]; split_ifs <;> omega
      · have e : ((if α 0 then 1 else 0) + 2 * enc (fun i => α (i + 1))) / 2 =
            enc (fun i => α (i + 1)) := by split_ifs <;> omega
        rw [e, hde]
        funext i
        unfold cons
        rcases i with _ | i
        · cases h : α 0 <;> simp [h] <;> omega
        · simp
    · have hm2 : m / 2 < 2 ^ N := by rw [pow_succ] at hm; omega
      obtain ⟨hs, hed⟩ := hd _ hm2
      beta_reduce
      refine ⟨?_, ?_⟩
      · intro i hi
        unfold cons
        rw [if_neg (by omega)]
        exact hs _ (by omega)
      · have e : (fun i => cons (m % 2 == 1) (dec (m / 2)) (i + 1)) = dec (m / 2) := by
          funext i; simp [cons]
        simp only [e, hed]
        unfold cons
        simp only [if_true]
        rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] <;> omega

theorem xor_congr (k : Nat) (f g : Nat → Bool) (h : ∀ j < k, f j = g j) : xorList k f = xorList k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [xorList]; rw [ih (fun j hj => h j (by omega)), h k (by omega)]

theorem xorF (k : Nat) : xorList k (fun _ => false) = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [xorList, ih]

theorem T0 (n : Nat) : (2 - eulerChar n 0).toNat = n := by
  have : 2 - eulerChar n 0 = ((n : Nat) : Int) := by unfold eulerChar; omega
  rw [this, Int.toNat_natCast]

theorem T1 (n k : Nat) (hk : 1 ≤ k) : (1 - eulerChar n k).toNat = n + k - 1 := by
  have : 1 - eulerChar n k = ((n + k - 1 : Nat) : Int) := by unfold eulerChar; omega
  rw [this, Int.toNat_natCast]

theorem T2 (n k : Nat) : (2 - eulerChar n k).toNat = n + k := by
  have : 2 - eulerChar n k = ((n + k : Nat) : Int) := by unfold eulerChar; omega
  rw [this, Int.toNat_natCast]

theorem card0 (n : Nat) : HasCard (IsH1Class n 0) (2 ^ n) :=
  transfer _ (Supp n) _ id id (fun α h => ⟨h.1, rfl⟩)
    (fun β h => ⟨⟨h, rfl⟩, rfl⟩) (suppCard n)

theorem cardk (n k : Nat) : HasCard (IsH1Class n (k + 1)) (2 ^ (n + k)) := by
  refine transfer _ (Supp (n + k)) _ (fun α i => if i < n + k then α i else false)
    (fun β i => if i = n + k then xorList k (fun j => β (n + j)) else β i) ?_ ?_ (suppCard _)
  · intro α ⟨hs, hc⟩
    unfold coboundary1 at hc
    simp only [xorList] at hc
    refine ⟨fun i hi => by simp; omega, ?_⟩
    funext i
    by_cases hi : i = n + k
    · subst hi
      simp only [if_true]
      rw [xor_congr k _ (fun j => α (n + j)) (fun j hj => by simp; omega)]
      revert hc
      cases xorList k (fun j => α (n + j)) <;> cases α (n + k) <;> simp
    · beta_reduce
      rw [if_neg hi]
      by_cases hl : i < n + k
      · simp [hl]
      · rw [if_neg hl, hs i (by omega)]
  · intro β hβ
    have hx : xorList k (fun j => (fun i => if i = n + k then xorList k (fun j => β (n + j)) else β i) (n + j)) =
        xorList k (fun j => β (n + j)) := xor_congr k _ _ (fun j hj => by simp; omega)
    refine ⟨⟨fun i hi => ?_, ?_⟩, ?_⟩
    · simp only
      rw [if_neg (by omega)]; exact hβ i (by omega)
    · unfold coboundary1
      simp only [xorList]
      rw [hx]
      simp
    · funext i
      by_cases hl : i < n + k
      · simp [hl]; omega
      · simp only [if_neg hl]; exact (hβ i (by omega)).symm

end OMA.P_mo_260008

open OMA.S_mo_260008 OMA.P_mo_260008 in
/-- Explicit binary encodings: closed classes are all functions supported on n bits, punctured classes are determined by their first n+k-1 bits. -/
theorem OMA.solution : type_of% @OMA.S_mo_260008.main := by
  intro n
  refine ⟨⟨fun ⟨α, _, h⟩ => by simp [coboundary1, xorList] at h, by rw [T0]; exact card0 n⟩,
    fun k hk => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [T1 n (k + 1) hk, T2, T1 n (k + 1 + 1) (by omega)]
    refine ⟨?_, by simpa using cardk n k, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun i => decide (i = n + k), fun i hi => by simp; omega, ?_⟩
      unfold coboundary1
      simp only [xorList]
      rw [xor_congr k _ (fun _ => false) (fun j hj => by simp; omega), xorF]
      simp
    · rw [show n + (k + 1) - 1 = n + k by omega, show n + (k + 1) = n + k + 1 by omega, pow_succ]; ring
    · rw [show n + (k + 1) - 1 = n + k by omega, show n + (k + 1) = n + k + 1 by omega, pow_succ]
      have : 0 < 2 ^ (n + k) := by positivity
      omega
    · intro α ⟨hs, _⟩
      refine ⟨fun i hi => by simp [restrictClass]; omega, ?_⟩
      unfold coboundary1
      rw [xor_congr _ _ (fun _ => false) (fun j hj => by simp [restrictClass]), xorF]
    · intro α β ⟨ha, _⟩ ⟨hb, _⟩ h
      funext i
      by_cases hi : i < n
      · have := congrFun h i; simpa [restrictClass, hi] using this
      · rw [ha i (by omega), hb i (by omega)]
    · rw [show n + (k + 1 + 1) - 1 = n + (k + 1) - 1 + 1 by omega, pow_succ]; ring
  · refine ⟨fun β ⟨hs, hc⟩ => ⟨β, ⟨fun i hi => ?_, rfl⟩, ?_⟩, by rw [T1 n 1 le_rfl, T0]; rfl⟩
    · simp [coboundary1, xorList] at hc
      by_cases h : i = n
      · subst h; simpa using hc
      · exact hs i (by omega)
    · simp [coboundary1, xorList] at hc
      funext i
      by_cases hi : i < n
      · simp [restrictClass, hi]
      · simp only [restrictClass, if_neg hi]
        by_cases h : i = n
        · subst h; exact hc.symm
        · exact (hs i (by omega)).symm
