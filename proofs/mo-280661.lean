import OMAStatements.S_mo_280661
import Mathlib


namespace OMA.Sol280661
open OMA.S_mo_280661

lemma ks_eq (k : Int) : koszulSign k = if Even k then 1 else -1 := by
  simp [koszulSign, Int.even_iff]

lemma par (a : Int) : (Even a ∧ ¬Odd a) ∨ (Odd a ∧ ¬Even a) := by
  rcases Int.even_or_odd a with h | h
  · exact Or.inl ⟨h, Int.not_odd_iff_even.mpr h⟩
  · exact Or.inr ⟨h, Int.not_even_iff_odd.mpr h⟩

lemma part1 (G : GradedMod) (op : GradedOp G) :
    (IsShiftedSkew op ↔ IsDecalageSym op) ∧
      (IsShiftedJacobi op ↔ IsDecalageJacobi op) ∧
      (IsShiftedLeibniz op ↔ IsDecalageLeibniz op) ∧
      (IsShiftedSkew op → ∀ x y : G.M, G.deg x = 0 → G.deg y = 0 → op.br x y = op.br y x) := by
  refine ⟨⟨fun hS x y => ?_, fun hD x y => ?_⟩, ⟨fun hS x y z => ?_, fun hD x y z => ?_⟩,
    ⟨fun hS x y => ?_, fun hD x y => ?_⟩, fun hS x y hx hy => ?_⟩
  · simp only [decalageBracket]
    rw [hS x y, G.smul_assoc, G.smul_assoc]
    congr 1
    rcases par (G.deg x) with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;> rcases par (G.deg y) with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;>
      simp [ks_eq, hx, hx', hy, hy', parity_simps]
  · have h := hD x y
    simp only [decalageBracket, G.smul_assoc] at h
    have hsq : koszulSign (G.deg x) * koszulSign (G.deg x) = 1 := by
      rcases par (G.deg x) with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;> simp [ks_eq, hx, hx', parity_simps]
    calc op.br x y = G.smul (koszulSign (G.deg x) * koszulSign (G.deg x)) (op.br x y) := by
          rw [hsq, G.one_smul]
      _ = G.smul (koszulSign (G.deg x)) (G.smul (koszulSign (G.deg x)) (op.br x y)) :=
          (G.smul_assoc _ _ _).symm
      _ = _ := by
          rw [h, G.smul_assoc]
          congr 1
          rcases par (G.deg x) with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;> rcases par (G.deg y) with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;>
            simp [ks_eq, hx, hx', hy, hy', parity_simps]
  · simp only [decalageBracket, G.deg_smul, op.deg_br, op.deg_d, op.br_smul_left,
      op.br_smul_right, op.d_smul, G.smul_assoc]
    rw [hS x y z]
    simp only [G.smul_add, G.smul_assoc]
    congr 1 <;> congr 1 <;>
    rcases par (G.deg x) with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;> rcases par (G.deg y) with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;>
      simp [ks_eq, hx, hx', hy, hy', parity_simps]
  · have h := hD x y z
    simp only [decalageBracket, G.deg_smul, op.deg_br, op.deg_d, op.br_smul_left,
      op.br_smul_right, op.d_smul, G.smul_assoc] at h
    have hsq : (koszulSign (G.deg x) * koszulSign (G.deg y)) *
        (koszulSign (G.deg x) * koszulSign (G.deg y)) = 1 := by
      rcases par (G.deg x) with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;> rcases par (G.deg y) with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;> simp [ks_eq, hx, hx', hy, hy', parity_simps]
    calc op.br x (op.br y z) = G.smul ((koszulSign (G.deg x) * koszulSign (G.deg y)) *
          (koszulSign (G.deg x) * koszulSign (G.deg y))) (op.br x (op.br y z)) := by
          rw [hsq, G.one_smul]
      _ = G.smul (koszulSign (G.deg x) * koszulSign (G.deg y))
          (G.smul (koszulSign (G.deg x) * koszulSign (G.deg y)) (op.br x (op.br y z))) :=
          (G.smul_assoc _ _ _).symm
      _ = _ := by
          rw [h]
          simp only [G.smul_add, G.smul_assoc]
          congr 1
          · have : koszulSign (G.deg x) * koszulSign (G.deg y) *
                (koszulSign (G.deg x + 1) * (koszulSign (G.deg x + G.deg y + 1) *
                  koszulSign (G.deg x))) = 1 := by
              rcases par (G.deg x) with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;> rcases par (G.deg y) with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;>
                simp [ks_eq, hx, hx', hy, hy', parity_simps]
            rw [this, G.one_smul]
          · congr 1
            rcases par (G.deg x) with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;> rcases par (G.deg y) with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;>
              simp [ks_eq, hx, hx', hy, hy', parity_simps]
  · simp only [decalageBracket, G.deg_smul, op.deg_br, op.deg_d, op.br_smul_left,
      op.br_smul_right, op.d_smul, G.smul_assoc, ← G.neg_one_smul]
    rw [hS x y]
    simp only [G.smul_add, G.smul_assoc]
    congr 1 <;> congr 1 <;>
    rcases par (G.deg x) with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;> simp [ks_eq, hx, hx', parity_simps]
  · have h := hD x y
    simp only [decalageBracket, G.deg_smul, op.deg_br, op.deg_d, op.br_smul_left,
      op.br_smul_right, op.d_smul, G.smul_assoc, ← G.neg_one_smul] at h
    have hsq : (-1 * koszulSign (G.deg x)) * (-1 * koszulSign (G.deg x)) = 1 := by
      rcases par (G.deg x) with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;> simp [ks_eq, hx, hx', parity_simps]
    calc op.d (op.br x y) = G.smul ((-1 * koszulSign (G.deg x)) * (-1 * koszulSign (G.deg x)))
          (op.d (op.br x y)) := by rw [hsq, G.one_smul]
      _ = G.smul (-1 * koszulSign (G.deg x)) (G.smul (-1 * koszulSign (G.deg x))
          (op.d (op.br x y))) := (G.smul_assoc _ _ _).symm
      _ = _ := by
          rw [h]
          simp only [G.smul_add, G.smul_assoc]
          congr 1
          · have : -1 * koszulSign (G.deg x) * koszulSign (G.deg x + 1) = 1 := by
              rcases par (G.deg x) with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;> simp [ks_eq, hx, hx', parity_simps]
            rw [this, G.one_smul]
          · congr 1
            rcases par (G.deg x) with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;> simp [ks_eq, hx, hx', parity_simps]
  · rw [hS x y, hx, hy]
    have : -koszulSign ((0 + 1) * (0 + 1)) = 1 := by decide
    rw [this, G.one_smul]

lemma natAbs_lt (k : Int) (N : Nat) (h : (N : Int) < k ∨ k < -(N : Int)) : N < k.natAbs := by
  rcases Int.natAbs_eq k with h' | h' <;> omega

lemma natAbs_gt (k : Int) (N : Nat) (h : N < k.natAbs) : (N : Int) < k ∨ k < -(N : Int) := by
  rcases Int.natAbs_eq k with h' | h' <;> omega

lemma part2 : ∀ (p₀ p₁ : LaurentPoly),
      (InO_U0 p₀ ∧ InO_U1 2 p₁ ∧ cechDiff p₀ p₁ = fun _ => 0) ↔
      (p₀ = p₁ ∧ ∀ k : Int, k < 0 ∨ 2 < k → p₀ k = 0) := by
  intro p₀ p₁
  constructor
  · rintro ⟨⟨_, h0⟩, ⟨_, h1⟩, hd⟩
    have heq : ∀ k, p₁ k = p₀ k := by
      intro k; have := congrFun hd k; simp only [cechDiff] at this; omega
    refine ⟨funext fun k => (heq k).symm, fun k hk => ?_⟩
    rcases hk with hk | hk
    · exact h0 k hk
    · rw [← heq]; exact h1 k hk
  · rintro ⟨rfl, hs⟩
    have hL : IsLaurent p₀ := ⟨2, fun k hk => hs k (by have := natAbs_gt k 2 hk; omega)⟩
    refine ⟨⟨hL, fun k hk => hs k (Or.inl hk)⟩, ⟨hL, fun k hk => hs k (Or.inr hk)⟩, ?_⟩
    funext k; simp [cechDiff]

lemma part3 : ∀ (f : LaurentPoly), IsLaurent f →
      ∃ p₀ p₁ : LaurentPoly, InO_U0 p₀ ∧ InO_U1 2 p₁ ∧ cechDiff p₀ p₁ = f := by
  rintro f ⟨N, hN⟩
  refine ⟨fun k => if 2 < k then -f k else 0, fun k => if k ≤ 2 then f k else 0,
    ⟨⟨N, fun k hk => by simp [hN k hk]⟩, fun k hk => ?_⟩,
    ⟨⟨N, fun k hk => by simp [hN k hk]⟩, fun k hk => ?_⟩, ?_⟩
  · simp only; rw [if_neg (by omega)]
  · simp only; rw [if_neg (by omega)]
  · funext k; simp only [cechDiff]; split_ifs <;> omega

lemma part4 : ∀ (f : LaurentPoly), IsLaurent f →
      ((∃ p₀ p₁ : LaurentPoly, InO_U0 p₀ ∧ InO_U1 (-2) p₁ ∧ cechDiff p₀ p₁ = f) ↔ f (-1) = 0) := by
  rintro f ⟨N, hN⟩
  constructor
  · rintro ⟨p₀, p₁, ⟨_, h0⟩, ⟨_, h1⟩, hd⟩
    rw [← hd]; simp only [cechDiff]
    rw [h0 (-1) (by norm_num), h1 (-1) (by norm_num)]; rfl
  · intro hf
    refine ⟨fun k => if 0 ≤ k then -f k else 0, fun k => if k ≤ -2 then f k else 0,
      ⟨⟨N, fun k hk => by simp [hN k hk]⟩, fun k hk => ?_⟩,
      ⟨⟨N, fun k hk => by simp [hN k hk]⟩, fun k hk => ?_⟩, ?_⟩
    · simp only; rw [if_neg (by omega)]
    · simp only; rw [if_neg (by omega)]
    · funext k; simp only [cechDiff]
      split_ifs with h1 h2
      · omega
      · omega
      · omega
      · have : k = -1 := by omega
        subst this; omega

lemma intSum_zero (lo : Int) (len : Nat) (f : Int → Int)
    (h : ∀ i : Nat, i < len → f (lo + i) = 0) : intSum lo len f = 0 := by
  induction len with
  | zero => rfl
  | succ n ih =>
    simp only [intSum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]; rfl

lemma mul01_zero (p q : Cech0P1) (Nq : Nat) (hq : ∀ k : Int, Nq < k.natAbs → q.p1 k = 0)
    (k : Int) (hk : (Nq + p.deg0 : Nat) < k.natAbs) : mul01 p q k = 0 := by
  unfold mul01
  apply intSum_zero
  intro i hi
  have h2 := natAbs_gt k _ hk
  rw [hq (k - (0 + (i : Int))) (natAbs_lt _ _ (by push_cast at h2 ⊢; omega)), mul_zero]

lemma part6 : ∀ (p q : Cech0P1),
      IsLaurent (cechBracketP1 p q) ∧ cechBracketP1 p q = cechBracketP1 q p := by
  intro p q
  obtain ⟨⟨Np, hp⟩, -⟩ := p.p1_supp
  obtain ⟨⟨Nq, hq⟩, -⟩ := q.p1_supp
  refine ⟨⟨Np + Nq + p.deg0 + q.deg0 + 1, fun k hk => ?_⟩, ?_⟩
  · have h2 := natAbs_gt k _ hk
    simp only [cechBracketP1]
    rw [mul01_zero p q Nq hq (k + 1) (natAbs_lt _ _ (by push_cast at h2 ⊢; omega)),
      mul01_zero q p Np hp (k + 1) (natAbs_lt _ _ (by push_cast at h2 ⊢; omega))]
    rfl
  · funext k; simp only [cechBracketP1]; ring

end OMA.Sol280661

open OMA.Sol280661 OMA.S_mo_280661 in
/-- Koszul-sign parity bookkeeping for the décalage equivalences; explicit Čech splittings
by truncating supports for the Laurent-polynomial parts. -/
theorem OMA.solution : type_of% @OMA.S_mo_280661.main := by
  refine ⟨part1, part2, part3, part4, ⟨?_, ?_⟩, part6, ?_, ?_, ?_⟩
  · refine ⟨1, fun k hk => ?_⟩
    simp only [atiyahP1]
    rw [if_neg]
    rintro rfl; simp at hk
  · intro h
    have hL : IsLaurent atiyahP1 := ⟨1, fun k hk => by
      simp only [atiyahP1]; rw [if_neg]; rintro rfl; simp at hk⟩
    have := (part4 atiyahP1 hL).mp h
    simp [atiyahP1] at this
  · funext k; simp [cechDiff, cartanP1]
  · decide
  · exact part3 _ (part6 cartanP1 cartanP1).1
