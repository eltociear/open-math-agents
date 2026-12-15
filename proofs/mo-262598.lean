import OMAStatements.S_mo_262598
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NormNum.Prime

namespace OMA.P_mo_262598

theorem sylow_unique (r s : ℕ) [hr : Fact r.Prime] (hs : s.Prime) (hrs : r ≠ s)
    (G : Type) [Group G] [Finite G] (hG : Nat.card G = r * s) (hns : ¬ s ≡ 1 [MOD r]) :
    Subsingleton (Sylow r G) ∧ ∀ P : Sylow r G, Nat.card P = r := by
  have hcardP : ∀ P : Sylow r G, Nat.card P = r := by
    intro P
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul hr.out.ne_zero hs.ne_zero,
      hr.out.factorization, hs.factorization]
    simp [Finsupp.single_apply, hrs.symm]
  refine ⟨?_, hcardP⟩
  let P : Sylow r G := default
  have hidx : (P : Subgroup G).index = s := by
    have h := (P : Subgroup G).card_mul_index
    rw [hcardP P, hG] at h
    exact (Nat.eq_of_mul_eq_mul_left hr.out.pos h)
  have hd : Nat.card (Sylow r G) ∣ s := hidx ▸ Sylow.card_dvd_index P
  have hm := card_sylow_modEq_one r G
  rcases (Nat.dvd_prime hs).1 hd with h | h
  · exact (Nat.card_eq_one_iff_unique.mp h).1
  · exact absurd (h ▸ hm) hns

theorem cyc (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hnd : ¬ p ∣ q - 1)
    (G : Type) [Group G] (hG : Nat.card G = p * q) : IsCyclic G := by
  have hfin : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hG]; exact Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have := Fact.mk hp
  have := Fact.mk hq
  have hne : p ≠ q := hpq.ne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hne
  obtain ⟨hsp, hcp⟩ := sylow_unique p q hq hne G hG (by
    intro h
    exact hnd ((Nat.modEq_iff_dvd' hq.one_lt.le).mp h.symm))
  obtain ⟨hsq, hcq⟩ := sylow_unique q p hp hne.symm G (by rw [hG, mul_comm]) (by
    intro h
    have h2 : p % q = 1 % q := h
    rw [Nat.mod_eq_of_lt hpq, Nat.mod_eq_of_lt hq.one_lt] at h2
    exact hp.one_lt.ne' h2)
  let P : Sylow p G := default
  let Q : Sylow q G := default
  have hPn : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
  have hQn : (Q : Subgroup G).Normal := Sylow.normal_of_subsingleton Q
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) p (by rw [hG]; exact dvd_mul_right p q)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) q (by rw [hG]; exact dvd_mul_left q p)
  have haP : a ∈ (P : Subgroup G) := by
    have hz : IsPGroup p (Subgroup.zpowers a) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha, pow_one])
    obtain ⟨P', hP'⟩ := hz.exists_le_sylow
    rw [Subsingleton.elim P' P] at hP'
    exact hP' (Subgroup.mem_zpowers a)
  have hbQ : b ∈ (Q : Subgroup G) := by
    have hz : IsPGroup q (Subgroup.zpowers b) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hb, pow_one])
    obtain ⟨Q', hQ'⟩ := hz.exists_le_sylow
    rw [Subsingleton.elim Q' Q] at hQ'
    exact hQ' (Subgroup.mem_zpowers b)
  have hdisj : Disjoint (P : Subgroup G) (Q : Subgroup G) := by
    rw [Subgroup.disjoint_def]
    intro x hxP hxQ
    have h1 : orderOf x ∣ p := hcp P ▸ Subgroup.orderOf_dvd_natCard _ hxP
    have h2 : orderOf x ∣ q := hcq Q ▸ Subgroup.orderOf_dvd_natCard _ hxQ
    have h3 : orderOf x ∣ 1 := hcop ▸ Nat.dvd_gcd h1 h2
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)
  have hcomm : Commute a b :=
    Subgroup.commute_of_normal_of_disjoint _ _ hPn hQn hdisj a b haP hbQ
  have hab : orderOf (a * b) = p * q := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; exact hcop), ha, hb]
  exact isCyclic_of_orderOf_eq_card (a * b) (by rw [hab, hG])

theorem both (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hnd : ¬ p ∣ q - 1) :
    (∀ (G : Type) [Group G], Nat.card G = p * q → IsCyclic G) ∧
      (∀ (G H : Type) [Group G] [Group H],
        Nat.card G = p * q → Nat.card H = p * q → Nonempty (G ≃* H)) := by
  refine ⟨fun G _ hG => cyc p q hp hq hpq hnd G hG, ?_⟩
  intro G H _ _ hG hH
  have := cyc p q hp hq hpq hnd G hG
  have := cyc p q hp hq hpq hnd H hH
  exact ⟨mulEquivOfCyclicCardEq (hG.trans hH.symm)⟩

end OMA.P_mo_262598

/-- Sylow counting forces unique normal Sylow p- and q-subgroups; commuting generators give an element of order pq. -/
theorem OMA.solution : type_of% @OMA.S_mo_262598.main := by
  refine ⟨fun p q hp hq hpq hnd => OMA.P_mo_262598.both p q hp hq hpq hnd, by norm_num, ?_⟩
  intro G H _ _ hG hH
  exact (OMA.P_mo_262598.both 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    G H (by rw [hG]) (by rw [hH])
