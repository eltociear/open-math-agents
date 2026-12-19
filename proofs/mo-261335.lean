import OMAStatements.S_mo_261335
import Mathlib
namespace OMA.P_mo_261335
open OMA.S_mo_261335 Polynomial Filter

def Sg (m : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Finset.range (m + 1)).sigma (fun a => Finset.range (m + 1 - 2 * a))
def U (m : ℕ) : Finset ((Σ _ : ℕ, ℕ) × ℕ) := Sg m ×ˢ Finset.range (m + 1)
def emb (u : (Σ _ : ℕ, ℕ) × ℕ) : Exponent := ((u.1.1 : ℤ), (u.1.2 : ℤ), (u.2 : ℤ))
def goodP (m : ℕ) (v : Exponent) : Prop :=
  0 ≤ v.1 ∧ v.1 ≤ m ∧ 0 ≤ v.2.1 ∧ 2 * v.1 + v.2.1 ≤ m ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ m
instance (m : ℕ) (v : Exponent) : Decidable (goodP m v) := by unfold goodP; infer_instance
def toN (v : Exponent) : (Σ _ : ℕ, ℕ) × ℕ := (⟨v.1.toNat, v.2.1.toNat⟩, v.2.2.toNat)

theorem toN_mem {m : ℕ} {v : Exponent} (h : goodP m v) : toN v ∈ U m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [U, Sg, toN, Finset.mem_product, Finset.mem_sigma, Finset.mem_range]
  omega

theorem emb_toN {m : ℕ} {v : Exponent} (h : goodP m v) : emb (toN v) = v := by
  obtain ⟨h1, -, h3, -, h5, -⟩ := h
  obtain ⟨a, b, c⟩ := v
  simp only [emb, toN, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h3, Int.toNat_of_nonneg h5]

theorem good_emb {m : ℕ} {u} (hu : u ∈ U m) : goodP m (emb u) := by
  obtain ⟨⟨a, b⟩, c⟩ := u
  simp only [U, Sg, Finset.mem_product, Finset.mem_sigma, Finset.mem_range] at hu
  simp only [goodP, emb]
  omega

theorem toN_emb (u : (Σ _ : ℕ, ℕ) × ℕ) : toN (emb u) = u := by
  obtain ⟨⟨a, b⟩, c⟩ := u
  simp [toN, emb]

theorem allowed_of_good {m : ℕ} {v : Exponent} (h : goodP m v) (c : Chart) : allowed m c v := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨c1, c2, c3⟩ := c
  simp only [allowed]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

theorem not_good {m : ℕ} {v : Exponent} (h : ¬ goodP m v) :
    ¬ allowed m (true, true, true) v ∨ ¬ allowed m (false, false, false) v := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ := hc
  simp only [ite_true, ite_false, Bool.false_eq_true] at a1 a2 a3 b1 b2 b3
  exact h ⟨b1, a1, b2, a2, b3, a3⟩

noncomputable def E (K : Type) [Field K] (m : ℕ) : sections K m ≃ₗ[K] (U m → K) where
  toFun f u := f.1 (true, true, true) (emb u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨fun _ v => if h : goodP m v then g ⟨toN v, toN_mem h⟩ else 0,
    fun c v hv => by
      show (if h : goodP m v then _ else 0) = 0
      rw [dif_neg]
      exact fun h => hv (allowed_of_good h c),
    fun _ _ _ => rfl⟩
  left_inv f := by
    obtain ⟨f, h1, h2⟩ := f
    apply Subtype.ext
    funext c v
    simp only
    split_ifs with h
    · rw [emb_toN h, h2]
    · rcases not_good h with hv | hv
      · rw [h2 c (true, true, true), h1 _ _ hv]
      · rw [h2 c (false, false, false), h1 _ _ hv]
  right_inv g := by
    funext u
    simp only
    rw [dif_pos (good_emb u.2)]
    exact congrArg g (Subtype.ext (toN_emb u.1))

def S (m : ℕ) : ℕ := ∑ a ∈ Finset.range (m + 1), (m + 1 - 2 * a)

theorem S_step (m : ℕ) : S (m + 2) = S m + (m + 3) := by
  simp only [S]
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have : ∀ a ∈ Finset.range (m + 1), m + 2 + 1 - 2 * (a + 1) = m + 1 - 2 * a := by
    intro a _; omega
  rw [Finset.sum_congr rfl this]
  omega

theorem S_formula (m : ℕ) : 4 * S m = (m + 2) ^ 2 - m % 2 := by
  induction m using Nat.twoStepInduction with
  | zero => simp [S]
  | one => simp [S, Finset.sum_range_succ]
  | more n ih _ =>
    rw [S_step, mul_add, ih]
    have : (n + 2) % 2 = n % 2 := by omega
    rw [this]
    have : n % 2 ≤ 1 := by omega
    have e1 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
    have e2 : (n + 2 + 2) ^ 2 = n * n + 8 * n + 16 := by ring
    rw [e1, e2]
    generalize n * n = t
    omega

theorem card_U (m : ℕ) : (U m).card = S m * (m + 1) := by
  simp [U, Sg, S, Finset.card_sigma]

theorem h_eq (K : Type) [Field K] (m : ℕ) : h K m = S m * (m + 1) := by
  rw [h, (E K m).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_U]

theorem poly (hf : ℕ → ℕ) (hh : ∀ m, 4 * hf m = ((m + 2) ^ 2 - m % 2) * (m + 1))
    (P : Polynomial ℝ) (B : ℝ) : ∃ m : ℕ, B < |(hf m : ℝ) - P.eval (m : ℝ)| := by
  by_contra hc
  push Not at hc
  have hR : ∀ m : ℕ, (4 * hf m : ℝ) = ((m : ℝ) + 2) ^ 2 * (m + 1) - ((m % 2 : ℕ) : ℝ) * (m + 1) := by
    intro m
    have h1 := congrArg (Nat.cast : ℕ → ℝ) (hh m)
    have hle : m % 2 ≤ (m + 2) ^ 2 := by
      have : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have : 4 ≤ (m + 2) ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ m + 2 by omega) 2)
      omega
    push_cast [Nat.cast_sub hle] at h1
    linarith
  set Q : Polynomial ℝ := 4 * P - (X + 2) ^ 2 * (X + 1) with hQ
  have hQe : ∀ m : ℕ, |Q.eval (m : ℝ) + ((m % 2 : ℕ) : ℝ) * (m + 1)| ≤ 4 * B := by
    intro m
    have := hc m
    have e : Q.eval (m : ℝ) + ((m % 2 : ℕ) : ℝ) * (m + 1) = -4 * ((hf m : ℝ) - P.eval (m : ℝ)) := by
      simp only [hQ, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_ofNat, eval_one]
      linarith [hR m]
    rw [e, abs_mul]
    norm_num
    linarith
  have heven : ∀ k : ℕ, |Q.eval ((2 * k : ℕ) : ℝ)| ≤ 4 * B := by
    intro k
    have := hQe (2 * k)
    rwa [Nat.mul_mod_right, Nat.cast_zero, zero_mul, add_zero] at this
  rcases le_or_gt Q.degree 0 with hd | hd
  · rw [eq_C_of_degree_le_zero hd] at hQe
    have h0 := hQe 0
    obtain ⟨k, hk⟩ := exists_nat_gt (8 * B)
    have h1 := hQe (2 * k + 1)
    have : (2 * k + 1) % 2 = 1 := by omega
    rw [this] at h1
    simp only [eval_C, Nat.cast_zero, Nat.zero_mod, zero_mul, add_zero] at h0 h1
    push_cast at h1
    have := (abs_le.mp h0).1
    have := (abs_le.mp h1).2
    linarith
  · have ht := (Q.abs_tendsto_atTop hd).eventually_gt_atTop (4 * B)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ht
    obtain ⟨k, hk⟩ := exists_nat_gt N
    have := hN ((2 * k : ℕ) : ℝ) (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    linarith [heven k]
end OMA.P_mo_261335

/-- The sections are functions on lattice points 0 ≤ a, 0 ≤ b, 2a + b ≤ m, 0 ≤ c ≤ m, so h = (m+1)·Σ_a (m+1-2a), and the parity term makes h differ from every polynomial unboundedly. -/
theorem OMA.solution : type_of% @OMA.S_mo_261335.main := by
  intro K _
  have hh : ∀ m, 4 * OMA.S_mo_261335.h K m = ((m + 2) ^ 2 - m % 2) * (m + 1) := by
    intro m
    rw [OMA.P_mo_261335.h_eq, ← mul_assoc, OMA.P_mo_261335.S_formula]
  exact ⟨hh, OMA.P_mo_261335.poly _ hh⟩
