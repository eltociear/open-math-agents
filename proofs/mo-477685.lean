import OMAStatements.S_mo_477685
/-! Proof idea: N_{lm}∘N_{mn}=N_{ln} by multiplying exponents. The limit over mu_d is identified with the
norm limit by y ↦ (n ↦ y_{p^n-1}); the inverse sends x to d ↦ x_N^((p^N-1)/d) for N = φ(d)
(Euler: d ∣ p^φ(d) - 1), well defined by compatibility through a common multiple. -/

namespace OMA.Sol477685

open OMA.S_mo_477685

theorem ddiv {a b c : ℕ} (hc : 0 < c) (hb : 0 < b) (hcb : c ∣ b) (hba : b ∣ a) :
    a / b * (b / c) = a / c := by
  obtain ⟨v, rfl⟩ := hcb
  obtain ⟨u, rfl⟩ := hba
  rw [Nat.mul_div_cancel_left u hb, Nat.mul_div_cancel_left v hc, mul_assoc,
    Nat.mul_div_cancel_left _ hc, mul_comm]

theorem one_lt_ppow (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : 0 < n) : 1 < p ^ n :=
  Nat.one_lt_pow hn.ne' hp.out.one_lt

theorem pos_ppow (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) : 0 < p ^ n - 1 := by
  have := one_lt_ppow p hn; omega

theorem coprime_ppow (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : 0 < n) : Nat.Coprime (p ^ n - 1) p := by
  have h1 : Nat.Coprime (p ^ n - 1) (p ^ n) :=
    (Nat.coprime_self_sub_left (one_lt_ppow p hn).le).2 (Nat.coprime_one_left _)
  exact h1.coprime_dvd_right (dvd_pow_self p hn.ne')

theorem pow_eq_one_of_mem (p : ℕ) [hp : Fact p.Prime] {n : ℕ}
    {x : (AlgebraicClosure (ZMod p))ˣ} (hx : x ^ (p ^ n) = x) : x ^ (p ^ n - 1) = 1 := by
  have h0 : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have := pow_sub_one_mul h0 x
  rw [hx] at this
  exact mul_right_cancel (this.trans (one_mul x).symm)

/-- compatibility through a common multiple -/
theorem key (p : ℕ) [Fact p.Prime] (x : normLimit p) (n n' : ℕ+) (d : ℕ) (hd : 0 < d)
    (h1 : d ∣ p ^ (n : ℕ) - 1) (h2 : d ∣ p ^ (n' : ℕ) - 1) :
    x.1 n ^ ((p ^ (n : ℕ) - 1) / d) = x.1 n' ^ ((p ^ (n' : ℕ) - 1) / d) := by
  have aux : ∀ k : ℕ+, (k : ℕ) ∣ ((n * n' : ℕ+) : ℕ) → d ∣ p ^ (k : ℕ) - 1 →
      x.1 k ^ ((p ^ (k : ℕ) - 1) / d) = x.1 (n * n') ^ ((p ^ ((n * n' : ℕ+) : ℕ) - 1) / d) := by
    intro k hk hdk
    rw [← x.2.2 k (n * n') hk, normMap, ← pow_mul,
      ddiv hd (pos_ppow p k.pos) hdk (Nat.pow_sub_one_dvd_pow_sub_one p hk)]
  rw [aux n (by simp) h1, aux n' (by simp) h2]

theorem totient_dvd (p : ℕ) [hp : Fact p.Prime] (d : {d : ℕ // 0 < d ∧ Nat.Coprime d p}) :
    (d : ℕ) ∣ p ^ (⟨Nat.totient d, Nat.totient_pos.2 d.2.1⟩ : ℕ+).1 - 1 := by
  have h := (Nat.ModEq.pow_totient d.2.2.symm).symm
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.out.pos)).1 h

end OMA.Sol477685

open OMA.S_mo_477685 OMA.Sol477685 in
theorem OMA.solution : type_of% @OMA.S_mo_477685.main := by
  intro p _
  refine ⟨?_, ?_⟩
  · intro l m n hlm hmn x _
    simp only [normMap, ← pow_mul]
    rw [ddiv (pos_ppow p l.pos) (pos_ppow p m.pos) (Nat.pow_sub_one_dvd_pow_sub_one p hlm)
      (Nat.pow_sub_one_dvd_pow_sub_one p hmn)]
  · let idx : ℕ+ → {d : ℕ // 0 < d ∧ Nat.Coprime d p} :=
      fun n => ⟨p ^ (n : ℕ) - 1, pos_ppow p n.pos, coprime_ppow p n.pos⟩
    let N : {d : ℕ // 0 < d ∧ Nat.Coprime d p} → ℕ+ :=
      fun d => ⟨Nat.totient d, Nat.totient_pos.2 d.2.1⟩
    have hN : ∀ d : {d : ℕ // 0 < d ∧ Nat.Coprime d p}, (d : ℕ) ∣ p ^ ((N d : ℕ+) : ℕ) - 1 := fun d => totient_dvd p d
    let Φ : rootLimit p → normLimit p := fun y =>
      ⟨fun n => y.1 (idx n), by
        refine ⟨fun n => ?_, fun m n hmn => ?_⟩
        · show y.1 (idx n) ^ (p ^ (n : ℕ)) = y.1 (idx n)
          have h := y.2.1 (idx n)
          have h0 : p ^ (n : ℕ) = (p ^ (n : ℕ) - 1) + 1 := by
            have := one_lt_ppow p n.pos; omega
          rw [h0, pow_succ]
          simp only [idx] at h ⊢
          rw [h, one_mul]
        · exact y.2.2 (idx m) (idx n) (Nat.pow_sub_one_dvd_pow_sub_one p hmn)⟩
    let Ψ : normLimit p → rootLimit p := fun x =>
      ⟨fun d => x.1 (N d) ^ ((p ^ ((N d : ℕ+) : ℕ) - 1) / d), by
        refine ⟨fun d => ?_, fun d d' hdd' => ?_⟩
        · rw [← pow_mul, Nat.div_mul_cancel (hN d)]
          exact pow_eq_one_of_mem p (x.2.1 (N d))
        · beta_reduce
          rw [← pow_mul]
          have hd'pos : 0 < (d' : ℕ) := d'.2.1
          rw [ddiv d.2.1 hd'pos hdd' (hN d')]
          exact key p x (N d') (N d) d d.2.1 (hdd'.trans (hN d')) (hN d)⟩
    have hleft : ∀ x, Φ (Ψ x) = x := by
      intro x
      apply Subtype.ext
      funext n
      show x.1 (N (idx n)) ^ ((p ^ ((N (idx n) : ℕ+) : ℕ) - 1) / (p ^ (n : ℕ) - 1)) = x.1 n
      rw [key p x (N (idx n)) n (p ^ (n : ℕ) - 1) (pos_ppow p n.pos) (hN (idx n))
        dvd_rfl, Nat.div_self (pos_ppow p n.pos), pow_one]
    have hright : ∀ y, Ψ (Φ y) = y := by
      intro y
      apply Subtype.ext
      funext d
      show y.1 (idx (N d)) ^ ((p ^ ((N d : ℕ+) : ℕ) - 1) / d) = y.1 d
      exact y.2.2 d (idx (N d)) (hN d)
    have hmul : ∀ a b : normLimit p, Ψ (a * b) = Ψ a * Ψ b := by
      intro a b
      apply Subtype.ext
      funext d
      show (a.1 (N d) * b.1 (N d)) ^ _ = a.1 (N d) ^ _ * b.1 (N d) ^ _
      rw [mul_pow]
    exact ⟨MulEquiv.mk ⟨Ψ, Φ, hleft, hright⟩ (fun a b => hmul a b)⟩
