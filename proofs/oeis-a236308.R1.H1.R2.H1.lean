import OMAReductions.R_oeis_a236308_R1_H1_R2
import Mathlib

/-!
# `oeis-a236308.R1.H1.R2.H1`: the finite range `p ≤ 400`

The statement is a finite computation.  We define a Boolean checker `chk p` that works purely
with kernel-friendly `ℕ` arithmetic (trial-division primality, the Catalan recurrence
`C (n+1) = C n * (2 (2n+1)) / (n+2)`, modular powers, a `gcd`-count for the totient), prove it
sound against the `Finset`/`ZMod`/`catalan`/`Nat.totient` formulation, and evaluate it in the
kernel for every prime `3 < p ≤ 400` (the inequality in fact holds for all of them, so the
exclusion hypotheses are not needed).
-/

namespace OMA.A236308H1

/-- Trial-division primality test. -/
def isP (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun m => decide (m < 2) || (n % m != 0))

theorem isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  rw [Nat.prime_def_lt']
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmn => ?_⟩
    rcases h m hmn with h' | h'
    · omega
    · exact h'
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hmn => ?_⟩
    by_cases hm : m < 2
    · exact Or.inl hm
    · exact Or.inr (h m (by omega) hmn)

/-- Catalan numbers through the first-order recurrence. -/
def cat : ℕ → ℕ
  | 0 => 1
  | n + 1 => cat n * (2 * (2 * n + 1)) / (n + 2)

theorem catalan_rec (n : ℕ) : (n + 2) * catalan (n + 1) = catalan n * (2 * (2 * n + 1)) := by
  have h1 := succ_mul_catalan_eq_centralBinom n
  have h2 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h3 := Nat.succ_mul_centralBinom_succ n
  rw [← h1, ← h2] at h3
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  calc (n + 1) * ((n + 2) * catalan (n + 1)) = 2 * (2 * n + 1) * ((n + 1) * catalan n) := h3
    _ = (n + 1) * (catalan n * (2 * (2 * n + 1))) := by ring

theorem cat_eq (n : ℕ) : cat n = catalan n := by
  induction n with
  | zero => simp [cat]
  | succ n ih =>
    rw [cat, ih, ← catalan_rec]
    exact Nat.mul_div_cancel_left _ (by omega)

/-- Totient as a `gcd` count. -/
def tot (n : ℕ) : ℕ := ((List.range n).filter (fun a => Nat.gcd n a == 1)).length

theorem card_filter_range (n : ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → Bool)
    (h : ∀ a < n, (f a = true ↔ P a)) :
    ((Finset.range n).filter P).card = ((List.range n).filter f).length := by
  have : (Finset.range n).filter P = ((List.range n).filter f).toFinset := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
      List.mem_range]
    constructor
    · rintro ⟨ha, hP⟩; exact ⟨ha, (h a ha).2 hP⟩
    · rintro ⟨ha, hf⟩; exact ⟨ha, (h a ha).1 hf⟩
  rw [this, List.toFinset_card_of_nodup (List.nodup_range.filter _)]

theorem tot_eq (n : ℕ) : tot n = n.totient := by
  rw [Nat.totient_eq_card_coprime, tot]
  symm
  apply card_filter_range
  intro a _
  simp [Nat.Coprime]

/-- The odd prime divisors of `p - 1`. -/
def rs (p : ℕ) : List ℕ :=
  (List.range p).filter (fun r => ((p - 1) % r == 0) && (r != 2) && isP r)

theorem mem_rs (p : ℕ) (hp : 3 < p) (r : ℕ) :
    r ∈ rs p ↔ r ∈ (p - 1).primeFactors.erase 2 := by
  simp only [rs, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    ne_eq, isP_iff, Finset.mem_erase, Nat.mem_primeFactors, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨_, ⟨hd, h2⟩, hr⟩
    exact ⟨h2, hr, hd, by omega⟩
  · rintro ⟨h2, hr, hd, h0⟩
    exact ⟨by have := Nat.le_of_dvd (by omega) hd; omega, ⟨hd, h2⟩, hr⟩

/-- Membership test for `Q`. -/
def qB (p q : ℕ) : Bool := decide (2 * q < p) && isP q

/-- Membership test for `A` (given membership in `Q`). -/
def aB (p q : ℕ) : Bool :=
  (rs p).all (fun r => (cat q % p) ^ ((p - 1) / r) % p != 1 % p)

theorem pow_iff (p q k : ℕ) :
    ((cat q % p) ^ k % p != 1 % p) = true ↔ (catalan q : ZMod p) ^ k ≠ 1 := by
  have h : (catalan q : ZMod p) ^ k = 1 ↔ catalan q ^ k % p = 1 % p := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    rfl
  rw [← Nat.pow_mod, cat_eq, bne_iff_ne, ne_eq, ne_eq, h]

/-- The checker. -/
def chk (p : ℕ) : Bool :=
  decide (((List.range p).filter (qB p)).length * tot (p - 1) ≤
    (p - 1) * ((List.range p).filter (fun q => qB p q && aB p q)).length)

theorem chk_sound (p : ℕ) (hp : 3 < p) (h : chk p = true) :
    let N := p-1
    let Q := (Finset.range p).filter (fun q => q.Prime ∧ 2*q<p)
    let A := Q.filter (fun q => ∀ r ∈ N.primeFactors.erase 2,
      (catalan q : ZMod p) ^ (N/r) ≠ 1)
    Q.card * N.totient ≤ N * A.card := by
  intro N Q A
  have hQ : Q.card = ((List.range p).filter (qB p)).length := by
    apply card_filter_range
    intro a _
    simp only [qB, Bool.and_eq_true, decide_eq_true_eq, isP_iff]
    tauto
  have hA : A.card = ((List.range p).filter (fun q => qB p q && aB p q)).length := by
    simp only [A, Q, Finset.filter_filter]
    apply card_filter_range
    intro a _
    simp only [qB, aB, Bool.and_eq_true, decide_eq_true_eq, isP_iff, List.all_eq_true,
      mem_rs p hp, pow_iff]
    tauto
  rw [hQ, hA, ← tot_eq]
  simpa [chk] using h

theorem all_chk : (List.range 401).all (fun p => !(isP p) || chk p) = true := by
  decide +kernel

end OMA.A236308H1

theorem OMA.solution : OMA.R_oeis_a236308_R1_H1_R2.H1 := by
  intro p hp hp3 _ _ _ _ hle
  have h := List.all_eq_true.1 OMA.A236308H1.all_chk p (List.mem_range.2 (by omega))
  rw [(OMA.A236308H1.isP_iff p).2 hp] at h
  exact OMA.A236308H1.chk_sound p hp3 (by simpa using h)
