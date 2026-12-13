import OMAStatements.S_mo_446642
import Mathlib.Tactic

namespace OMA.P_mo_446642

open OMA.S_mo_446642

/-- Formal series in `(z, x, y)`. -/
abbrev Ser (s t : ℕ) := ℤ → (Fin s → ℤ) → (Fin t → ℤ) → ℤ

/-- Backward difference of a one-variable coefficient function. -/
def D (g : ℤ → ℤ) : ℤ → ℤ := fun x => g x - g (x - 1)

theorem ite_iff (p q : Prop) [Decidable p] [Decidable q] (h : p ↔ q) (x y : ℤ) :
    (if p then x else y) = if q then x else y := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

theorem ite3 (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] (x y : ℤ) :
    (if p then (if q then x else 0) * (if r then y else 0) else 0) =
      if p ∧ q ∧ r then x * y else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]

theorem ite2 (p q : Prop) [Decidable p] [Decidable q] (x : ℤ) :
    (if p ∧ q then x else 0) = if p then (if q then x else 0) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem prodP {s : ℕ} (P : ℤ → Prop) [DecidablePred P] (ε : ℤ) (α : Fin s → ℤ) :
    ∏ i, (if P (α i) then ε else 0) = if ∀ i, P (α i) then ε ^ s else 0 := by
  by_cases h : ∀ i, P (α i)
  · have e : ∀ i ∈ Finset.univ, (if P (α i) then ε else 0) = ε := fun i _ => if_pos (h i)
    rw [if_pos h, Finset.prod_congr rfl e]
    simp
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem sum_upd {s : ℕ} (w α : Fin s → ℤ) (i : Fin s) :
    ∑ k, w k * Function.update α i (α i - 1) k = (∑ k, w k * α k) - w i := by
  have h : ∀ k, w k * Function.update α i (α i - 1) k =
      w k * α k - (if k = i then w i else 0) := by
    intro k
    by_cases hk : k = i
    · rw [hk, Function.update_self, if_pos rfl]
      ring
    · rw [Function.update_of_ne hk, if_neg hk, sub_zero]
  rw [Finset.sum_congr rfl (fun k _ => h k), Finset.sum_sub_distrib]
  simp

theorem prod_upd {s : ℕ} (A : Fin s → ℤ → ℤ) (α : Fin s → ℤ) (i : Fin s) :
    (∏ k, A k (α k)) - ∏ k, A k (Function.update α i (α i - 1) k) =
      ∏ k, Function.update A i (D (A i)) k (α k) := by
  have h1 : ∏ k, A k (α k) = A i (α i) * ∏ k ∈ Finset.univ.erase i, A k (α k) :=
    (Finset.mul_prod_erase Finset.univ (fun k => A k (α k)) (Finset.mem_univ i)).symm
  have h2 : ∏ k, A k (Function.update α i (α i - 1) k) =
      A i (Function.update α i (α i - 1) i) *
        ∏ k ∈ Finset.univ.erase i, A k (Function.update α i (α i - 1) k) :=
    (Finset.mul_prod_erase Finset.univ (fun k => A k (Function.update α i (α i - 1) k))
      (Finset.mem_univ i)).symm
  have h3 : ∏ k, Function.update A i (D (A i)) k (α k) =
      Function.update A i (D (A i)) i (α i) *
        ∏ k ∈ Finset.univ.erase i, Function.update A i (D (A i)) k (α k) :=
    (Finset.mul_prod_erase Finset.univ (fun k => Function.update A i (D (A i)) k (α k))
      (Finset.mem_univ i)).symm
  have e2 : ∏ k ∈ Finset.univ.erase i, A k (Function.update α i (α i - 1) k) =
      ∏ k ∈ Finset.univ.erase i, A k (α k) :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have e3 : ∏ k ∈ Finset.univ.erase i, Function.update A i (D (A i)) k (α k) =
      ∏ k ∈ Finset.univ.erase i, A k (α k) :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [h1, h2, h3, e2, e3, Function.update_self, Function.update_self]
  simp only [D]
  ring

/-! ### Product-form series -/

/-- Series supported on `n = linForm - c` with product-form coefficient. -/
def FAB {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) (A : Fin s → ℤ → ℤ)
    (B : Fin t → ℤ → ℤ) : Ser s t :=
  fun n α β => if n = linForm a b α β - c then (∏ i, A i (α i)) * (∏ j, B j (β j)) else 0

theorem lin_updX {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (α : Fin s → ℤ) (β : Fin t → ℤ)
    (i : Fin s) :
    linForm a b (Function.update α i (α i - 1)) β = linForm a b α β - (a i : ℤ) := by
  have h : ∑ k, (a k : ℤ) * Function.update α i (α i - 1) k =
      (∑ k, (a k : ℤ) * α k) - (a i : ℤ) := sum_upd (fun k => (a k : ℤ)) α i
  unfold linForm
  rw [h]
  ring

theorem lin_updY {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (α : Fin s → ℤ) (β : Fin t → ℤ)
    (j : Fin t) :
    linForm a b α (Function.update β j (β j - 1)) = linForm a b α β + (b j : ℤ) := by
  have h : ∑ k, (b k : ℤ) * Function.update β j (β j - 1) k =
      (∑ k, (b k : ℤ) * β k) - (b j : ℤ) := sum_upd (fun k => (b k : ℤ)) β j
  unfold linForm
  rw [h]
  ring

theorem LX {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) (A : Fin s → ℤ → ℤ)
    (B : Fin t → ℤ → ℤ) (i : Fin s) :
    mulOneSubX a i (FAB a b c A B) = FAB a b c (Function.update A i (D (A i))) B := by
  funext n α β
  show (if n = linForm a b α β - c then (∏ k, A k (α k)) * (∏ j, B j (β j)) else 0) -
      (if n - (a i : ℤ) = linForm a b (Function.update α i (α i - 1)) β - c then
        (∏ k, A k (Function.update α i (α i - 1) k)) * (∏ j, B j (β j)) else 0) =
    if n = linForm a b α β - c then
      (∏ k, Function.update A i (D (A i)) k (α k)) * (∏ j, B j (β j)) else 0
  rw [lin_updX]
  by_cases h : n = linForm a b α β - c
  · have h' : n - (a i : ℤ) = linForm a b α β - (a i : ℤ) - c := by linarith
    rw [if_pos h, if_pos h', if_pos h, ← prod_upd]
    ring
  · have h' : ¬ (n - (a i : ℤ) = linForm a b α β - (a i : ℤ) - c) := fun hh => h (by linarith)
    rw [if_neg h, if_neg h', if_neg h, sub_zero]

theorem LY {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) (A : Fin s → ℤ → ℤ)
    (B : Fin t → ℤ → ℤ) (j : Fin t) :
    mulOneSubY b j (FAB a b c A B) = FAB a b c A (Function.update B j (D (B j))) := by
  funext n α β
  show (if n = linForm a b α β - c then (∏ k, A k (α k)) * (∏ k, B k (β k)) else 0) -
      (if n + (b j : ℤ) = linForm a b α (Function.update β j (β j - 1)) - c then
        (∏ k, A k (α k)) * (∏ k, B k (Function.update β j (β j - 1) k)) else 0) =
    if n = linForm a b α β - c then
      (∏ k, A k (α k)) * (∏ k, Function.update B j (D (B j)) k (β k)) else 0
  rw [lin_updY]
  by_cases h : n = linForm a b α β - c
  · have h' : n + (b j : ℤ) = linForm a b α β + (b j : ℤ) - c := by linarith
    rw [if_pos h, if_pos h', if_pos h, ← prod_upd]
    ring
  · have h' : ¬ (n + (b j : ℤ) = linForm a b α β + (b j : ℤ) - c) := fun hh => h (by linarith)
    rw [if_neg h, if_neg h', if_neg h, sub_zero]

theorem fold_FABX {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) (B : Fin t → ℤ → ℤ)
    (l : List (Fin s)) (hl : l.Nodup) (A : Fin s → ℤ → ℤ) :
    l.foldl (fun acc i => mulOneSubX a i acc) (FAB a b c A B) =
      FAB a b c (fun k => if k ∈ l then D (A k) else A k) B := by
  induction l generalizing A with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, LX, ih (List.nodup_cons.mp hl).2]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk
      simp [(List.nodup_cons.mp hl).1]
    · simp [Function.update_of_ne hk, hk]

theorem fold_FABY {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) (A : Fin s → ℤ → ℤ)
    (l : List (Fin t)) (hl : l.Nodup) (B : Fin t → ℤ → ℤ) :
    l.foldl (fun acc j => mulOneSubY b j acc) (FAB a b c A B) =
      FAB a b c A (fun k => if k ∈ l then D (B k) else B k) := by
  induction l generalizing B with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, LY, ih (List.nodup_cons.mp hl).2]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk
      simp [(List.nodup_cons.mp hl).1]
    · simp [Function.update_of_ne hk, hk]

theorem FAB_delta {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    FAB a b c (fun _ x => if x = 0 then 1 else 0) (fun _ x => if x = 0 then 1 else 0) =
      monomialZ (-c) := by
  funext n α β
  show (if n = linForm a b α β - c then
      (∏ i, (if α i = 0 then (1 : ℤ) else 0)) * (∏ j, (if β j = 0 then (1 : ℤ) else 0)) else 0) =
    if n = -c ∧ (∀ i, α i = 0) ∧ (∀ j, β j = 0) then 1 else 0
  have hA : ∏ i, (if α i = 0 then (1 : ℤ) else 0) = if ∀ i, α i = 0 then (1 : ℤ) ^ s else 0 :=
    prodP (fun x => x = 0) 1 α
  have hB : ∏ j, (if β j = 0 then (1 : ℤ) else 0) = if ∀ j, β j = 0 then (1 : ℤ) ^ t else 0 :=
    prodP (fun x => x = 0) 1 β
  rw [hA, hB, ite3]
  have hl : (∀ i, α i = 0) → (∀ j, β j = 0) → linForm a b α β = 0 := by
    intro h1 h2
    unfold linForm
    simp [h1, h2]
  by_cases h : n = linForm a b α β - c ∧ (∀ i, α i = 0) ∧ ∀ j, β j = 0
  · have h' : n = -c ∧ (∀ i, α i = 0) ∧ ∀ j, β j = 0 :=
      ⟨by rw [h.1, hl h.2.1 h.2.2]; ring, h.2⟩
    rw [if_pos h, if_pos h']
    simp
  · have h' : ¬ (n = -c ∧ (∀ i, α i = 0) ∧ ∀ j, β j = 0) := fun hh =>
      h ⟨by rw [hh.1, hl hh.2.1 hh.2.2]; ring, hh.2⟩
    rw [if_neg h, if_neg h']

theorem D_ge : D (fun x => if 0 ≤ x then (1 : ℤ) else 0) = fun x => if x = 0 then 1 else 0 := by
  funext x
  show (if 0 ≤ x then (1 : ℤ) else 0) - (if 0 ≤ x - 1 then (1 : ℤ) else 0) =
    if x = 0 then 1 else 0
  split_ifs <;> omega

theorem D_lt : D (fun x => if x < 0 then (-1 : ℤ) else 0) = fun x => if x = 0 then 1 else 0 := by
  funext x
  show (if x < 0 then (-1 : ℤ) else 0) - (if x - 1 < 0 then (-1 : ℤ) else 0) =
    if x = 0 then 1 else 0
  split_ifs <;> omega

theorem denom_FAB {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) (A : Fin s → ℤ → ℤ)
    (B : Fin t → ℤ → ℤ) (hA : ∀ i, D (A i) = fun x => if x = 0 then 1 else 0)
    (hB : ∀ j, D (B j) = fun x => if x = 0 then 1 else 0) :
    mulDenom a b (FAB a b c A B) = monomialZ (-c) := by
  unfold mulDenom
  rw [fold_FABX a b c B _ (List.nodup_finRange s) A, fold_FABY a b c _ _ (List.nodup_finRange t) B]
  have eA : (fun k => if k ∈ List.finRange s then D (A k) else A k) =
      fun _ x => if x = 0 then 1 else 0 := by
    funext k
    rw [if_pos (List.mem_finRange k), hA k]
  have eB : (fun k => if k ∈ List.finRange t then D (B k) else B k) =
      fun _ x => if x = 0 then 1 else 0 := by
    funext k
    rw [if_pos (List.mem_finRange k), hB k]
  rw [eA, eB]
  exact FAB_delta a b c

theorem seriesAnn_eq {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    seriesAnn a b c = FAB a b c (fun _ x => if 0 ≤ x then 1 else 0)
      (fun _ x => if 0 ≤ x then 1 else 0) := by
  funext n α β
  show (if n = linForm a b α β - c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) then (1 : ℤ) else 0) =
    if n = linForm a b α β - c then
      (∏ i, (if 0 ≤ α i then (1 : ℤ) else 0)) * (∏ j, (if 0 ≤ β j then (1 : ℤ) else 0)) else 0
  have hA : ∏ i, (if 0 ≤ α i then (1 : ℤ) else 0) = if ∀ i, 0 ≤ α i then (1 : ℤ) ^ s else 0 :=
    prodP (fun x => 0 ≤ x) 1 α
  have hB : ∏ j, (if 0 ≤ β j then (1 : ℤ) else 0) = if ∀ j, 0 ≤ β j then (1 : ℤ) ^ t else 0 :=
    prodP (fun x => 0 ≤ x) 1 β
  rw [hA, hB, ite3]
  simp

theorem seriesZero_eq {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    seriesZero a b c = FAB a b c (fun _ x => if 0 ≤ x then 1 else 0)
      (fun _ x => if x < 0 then -1 else 0) := by
  funext n α β
  show (if n = linForm a b α β - c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, β j < 0) then (-1 : ℤ) ^ t else 0) =
    if n = linForm a b α β - c then
      (∏ i, (if 0 ≤ α i then (1 : ℤ) else 0)) * (∏ j, (if β j < 0 then (-1 : ℤ) else 0)) else 0
  have hA : ∏ i, (if 0 ≤ α i then (1 : ℤ) else 0) = if ∀ i, 0 ≤ α i then (1 : ℤ) ^ s else 0 :=
    prodP (fun x => 0 ≤ x) 1 α
  have hB : ∏ j, (if β j < 0 then (-1 : ℤ) else 0) = if ∀ j, β j < 0 then (-1 : ℤ) ^ t else 0 :=
    prodP (fun x => x < 0) (-1) β
  rw [hA, hB, ite3]
  simp

theorem seriesInfty_eq {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    seriesInfty a b c = FAB a b c (fun _ x => if x < 0 then -1 else 0)
      (fun _ x => if 0 ≤ x then 1 else 0) := by
  funext n α β
  show (if n = linForm a b α β - c ∧ (∀ i, α i < 0) ∧ (∀ j, 0 ≤ β j) then (-1 : ℤ) ^ s else 0) =
    if n = linForm a b α β - c then
      (∏ i, (if α i < 0 then (-1 : ℤ) else 0)) * (∏ j, (if 0 ≤ β j then (1 : ℤ) else 0)) else 0
  have hA : ∏ i, (if α i < 0 then (-1 : ℤ) else 0) = if ∀ i, α i < 0 then (-1 : ℤ) ^ s else 0 :=
    prodP (fun x => x < 0) (-1) α
  have hB : ∏ j, (if 0 ≤ β j then (1 : ℤ) else 0) = if ∀ j, 0 ≤ β j then (1 : ℤ) ^ t else 0 :=
    prodP (fun x => 0 ≤ x) 1 β
  rw [hA, hB, ite3]
  simp

theorem denomAnn {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    mulDenom a b (seriesAnn a b c) = monomialZ (-c) := by
  rw [seriesAnn_eq]
  exact denom_FAB a b c _ _ (fun _ => D_ge) (fun _ => D_ge)

theorem denomZero {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    mulDenom a b (seriesZero a b c) = monomialZ (-c) := by
  rw [seriesZero_eq]
  exact denom_FAB a b c _ _ (fun _ => D_ge) (fun _ => D_lt)

theorem denomInfty {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    mulDenom a b (seriesInfty a b c) = monomialZ (-c) := by
  rw [seriesInfty_eq]
  exact denom_FAB a b c _ _ (fun _ => D_lt) (fun _ => D_ge)

/-! ### Shift operators, boundedness and uniqueness -/

/-- `T F = F - (F shifted by δ in z and by a bijection in the exponents)`. -/
def Shift {s t : ℕ} (T : Ser s t → Ser s t) (δ : ℤ) : Prop :=
  ∃ (f g : (Fin s → ℤ) × (Fin t → ℤ) → (Fin s → ℤ) × (Fin t → ℤ)), (∀ x, f (g x) = x) ∧
    ∀ (F : Ser s t) (n : ℤ) (α : Fin s → ℤ) (β : Fin t → ℤ),
      T F n α β = F n α β - F (n + δ) (f (α, β)).1 (f (α, β)).2

/-- Vanishing for `ε * n` small. -/
def Bd {s t : ℕ} (ε : ℤ) (F : Ser s t) : Prop :=
  ∃ N : ℤ, ∀ n, ε * n < N → ∀ α β, F n α β = 0

theorem shiftX {s t : ℕ} (a : Fin s → ℕ) (i : Fin s) :
    Shift (mulOneSubX (t := t) a i) (-(a i : ℤ)) := by
  refine ⟨fun x => (Function.update x.1 i (x.1 i - 1), x.2),
    fun x => (Function.update x.1 i (x.1 i + 1), x.2), ?_, ?_⟩
  · intro x
    ext k
    · by_cases hk : k = i
      · subst hk
        simp
      · simp [Function.update_of_ne hk]
    · rfl
  · intro F n α β
    show F n α β - F (n - (a i : ℤ)) (Function.update α i (α i - 1)) β =
      F n α β - F (n + -(a i : ℤ)) (Function.update α i (α i - 1)) β
    rw [sub_eq_add_neg n]

theorem shiftY {s t : ℕ} (b : Fin t → ℕ) (j : Fin t) :
    Shift (mulOneSubY (s := s) b j) (b j : ℤ) := by
  refine ⟨fun x => (x.1, Function.update x.2 j (x.2 j - 1)),
    fun x => (x.1, Function.update x.2 j (x.2 j + 1)), ?_, ?_⟩
  · intro x
    ext k
    · rfl
    · by_cases hk : k = j
      · subst hk
        simp
      · simp [Function.update_of_ne hk]
  · intro F n α β
    rfl

theorem T_sub {s t : ℕ} {T : Ser s t → Ser s t} {δ : ℤ} (hT : Shift T δ) (F F' : Ser s t) :
    T (F - F') = T F - T F' := by
  obtain ⟨f, g, hfg, hT⟩ := hT
  funext n α β
  show T (F - F') n α β = T F n α β - T F' n α β
  rw [hT, hT, hT]
  show F n α β - F' n α β - (F (n + δ) (f (α, β)).1 (f (α, β)).2 -
    F' (n + δ) (f (α, β)).1 (f (α, β)).2) = _
  ring

theorem bd_T {s t : ℕ} {T : Ser s t → Ser s t} {δ ε : ℤ} (hT : Shift T δ)
    (hε : ε = 1 ∨ ε = -1) {F : Ser s t} (hF : Bd ε F) : Bd ε (T F) := by
  obtain ⟨N, hN⟩ := hF
  obtain ⟨f, g, hfg, hT⟩ := hT
  refine ⟨N - |δ|, fun n hn α β => ?_⟩
  have h0 := abs_nonneg δ
  have h1 : ε * n < N := by linarith
  have h3 : ε * δ ≤ |δ| := by
    rcases hε with rfl | rfl
    · simpa using le_abs_self δ
    · simpa using neg_le_abs δ
  have h2 : ε * (n + δ) < N := by
    have e : ε * (n + δ) = ε * n + ε * δ := by ring
    rw [e]
    linarith
  rw [hT, hN n h1, hN _ h2, sub_zero]

theorem vanish {s t : ℕ} {T : Ser s t → Ser s t} {δ ε : ℤ} (hT : Shift T δ) (hδ : δ ≠ 0)
    (hε : ε = 1 ∨ ε = -1) {F : Ser s t} (hF : Bd ε F) (h0 : T F = 0) : F = 0 := by
  obtain ⟨f, g, hfg, hT⟩ := hT
  obtain ⟨N, hN⟩ := hF
  have fwd : ∀ n α β, F n α β = F (n + δ) (f (α, β)).1 (f (α, β)).2 := by
    intro n α β
    have h : T F n α β = 0 := congrFun (congrFun (congrFun h0 n) α) β
    rw [hT] at h
    exact sub_eq_zero.mp h
  have bwd : ∀ n α β, F n α β = F (n - δ) (g (α, β)).1 (g (α, β)).2 := by
    intro n α β
    have h := fwd (n - δ) (g (α, β)).1 (g (α, β)).2
    rw [sub_add_cancel] at h
    have e : f ((g (α, β)).1, (g (α, β)).2) = (α, β) := hfg (α, β)
    rw [e] at h
    exact h.symm
  have chain : ∀ k : ℕ, ∀ n α β,
      (∃ α' β', F n α β = F (n + (k : ℤ) * δ) α' β') ∧
      (∃ α' β', F n α β = F (n - (k : ℤ) * δ) α' β') := by
    intro k
    induction k with
    | zero =>
      intro n α β
      exact ⟨⟨α, β, by simp⟩, ⟨α, β, by simp⟩⟩
    | succ k ih =>
      intro n α β
      obtain ⟨⟨α1, β1, h1⟩, ⟨α2, β2, h2⟩⟩ := ih n α β
      have e1 : n + ((k + 1 : ℕ) : ℤ) * δ = n + (k : ℤ) * δ + δ := by
        push_cast
        ring
      have e2 : n - ((k + 1 : ℕ) : ℤ) * δ = n - (k : ℤ) * δ - δ := by
        push_cast
        ring
      rw [e1, e2]
      exact ⟨⟨_, _, h1.trans (fwd _ _ _)⟩, ⟨_, _, h2.trans (bwd _ _ _)⟩⟩
  funext n α β
  show F n α β = 0
  have hεδ : ε * δ ≠ 0 := by
    rcases hε with rfl | rfl
    · simpa using hδ
    · simpa using hδ
  obtain ⟨k, hk1⟩ : ∃ k : ℕ, ε * n - N < (k : ℤ) :=
    ⟨(ε * n - N).toNat + 1, by
      have := Int.self_le_toNat (ε * n - N)
      push_cast
      linarith⟩
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  rcases lt_or_gt_of_ne hεδ with hneg | hpos
  · obtain ⟨⟨α', β', h⟩, _⟩ := chain k n α β
    rw [h]
    apply hN
    have e : ε * (n + (k : ℤ) * δ) = ε * n + (k : ℤ) * (ε * δ) := by ring
    rw [e]
    have h4 := mul_nonneg hk0 (show (0 : ℤ) ≤ -(ε * δ) - 1 by linarith)
    linarith
  · obtain ⟨_, ⟨α', β', h⟩⟩ := chain k n α β
    rw [h]
    apply hN
    have e : ε * (n - (k : ℤ) * δ) = ε * n - (k : ℤ) * (ε * δ) := by ring
    rw [e]
    have h4 := mul_nonneg hk0 (show (0 : ℤ) ≤ ε * δ - 1 by linarith)
    linarith

theorem fold_bd {s t : ℕ} {ι : Type} (T : ι → Ser s t → Ser s t) (δ : ι → ℤ) {ε : ℤ}
    (hT : ∀ i, Shift (T i) (δ i)) (hε : ε = 1 ∨ ε = -1) (l : List ι) (F : Ser s t)
    (hF : Bd ε F) : Bd ε (l.foldl (fun acc i => T i acc) F) := by
  induction l generalizing F with
  | nil => simpa using hF
  | cons i l ih =>
    rw [List.foldl_cons]
    exact ih _ (bd_T (hT i) hε hF)

theorem fold_sub {s t : ℕ} {ι : Type} (T : ι → Ser s t → Ser s t) (δ : ι → ℤ)
    (hT : ∀ i, Shift (T i) (δ i)) (l : List ι) (F F' : Ser s t) :
    l.foldl (fun acc i => T i acc) (F - F') =
      l.foldl (fun acc i => T i acc) F - l.foldl (fun acc i => T i acc) F' := by
  induction l generalizing F F' with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, T_sub (hT i)]
    exact ih _ _

theorem fold_vanish {s t : ℕ} {ι : Type} (T : ι → Ser s t → Ser s t) (δ : ι → ℤ) {ε : ℤ}
    (hT : ∀ i, Shift (T i) (δ i)) (hδ : ∀ i, δ i ≠ 0) (hε : ε = 1 ∨ ε = -1) (l : List ι)
    (F : Ser s t) (hF : Bd ε F) (h : l.foldl (fun acc i => T i acc) F = 0) : F = 0 := by
  induction l generalizing F with
  | nil => simpa using h
  | cons i l ih =>
    rw [List.foldl_cons] at h
    exact vanish (hT i) (hδ i) hε hF (ih _ (bd_T (hT i) hε hF) h)

theorem uniq {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (F F' : Ser s t) (hF : Bd ε F) (hF' : Bd ε F')
    (h : mulDenom a b F = mulDenom a b F') : F = F' := by
  have hX : ∀ i, Shift (mulOneSubX (t := t) a i) (-(a i : ℤ)) := fun i => shiftX a i
  have hY : ∀ j, Shift (mulOneSubY (s := s) b j) (b j : ℤ) := fun j => shiftY b j
  have hXne : ∀ i, -(a i : ℤ) ≠ 0 := fun i => by have := ha i; omega
  have hYne : ∀ j, (b j : ℤ) ≠ 0 := fun j => by have := hb j; omega
  have hsub : Bd ε (F - F') := by
    obtain ⟨N, hN⟩ := hF
    obtain ⟨N', hN'⟩ := hF'
    refine ⟨min N N', fun n hn α β => ?_⟩
    show F n α β - F' n α β = 0
    rw [hN n (lt_of_lt_of_le hn (min_le_left _ _)), hN' n (lt_of_lt_of_le hn (min_le_right _ _)),
      sub_zero]
  have h0 : mulDenom a b (F - F') = 0 := by
    unfold mulDenom
    rw [fold_sub (fun i => mulOneSubX a i) (fun i => -(a i : ℤ)) hX,
      fold_sub (fun j => mulOneSubY b j) (fun j => (b j : ℤ)) hY]
    exact sub_eq_zero.mpr h
  unfold mulDenom at h0
  have h1 := fold_vanish (fun j => mulOneSubY b j) (fun j => (b j : ℤ)) hY hYne hε _ _
    (fold_bd (fun i => mulOneSubX a i) (fun i => -(a i : ℤ)) hX hε _ _ hsub) h0
  have h2 := fold_vanish (fun i => mulOneSubX a i) (fun i => -(a i : ℤ)) hX hXne hε _ _ hsub h1
  exact sub_eq_zero.mp h2

/-! ### Support bounds -/

theorem linZ_ge {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (α : Fin s → ℤ) (β : Fin t → ℤ)
    (h2 : ∀ i, 0 ≤ α i) (h3 : ∀ j, β j < 0) : ∑ j, (b j : ℤ) ≤ linForm a b α β := by
  unfold linForm
  have hA : 0 ≤ ∑ i, (a i : ℤ) * α i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (h2 i)
  have hB : ∑ j, (b j : ℤ) * β j ≤ ∑ j, -(b j : ℤ) := Finset.sum_le_sum fun j _ => by
    have h := h3 j
    have hb := Int.natCast_nonneg (b j)
    nlinarith [mul_nonneg hb (show (0 : ℤ) ≤ -β j - 1 by linarith)]
  rw [Finset.sum_neg_distrib] at hB
  linarith

theorem linI_le {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (α : Fin s → ℤ) (β : Fin t → ℤ)
    (h2 : ∀ i, α i < 0) (h3 : ∀ j, 0 ≤ β j) : linForm a b α β ≤ -∑ i, (a i : ℤ) := by
  unfold linForm
  have hB : 0 ≤ ∑ j, (b j : ℤ) * β j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Int.natCast_nonneg _) (h3 j)
  have hA : ∑ i, (a i : ℤ) * α i ≤ ∑ i, -(a i : ℤ) := Finset.sum_le_sum fun i _ => by
    have h := h2 i
    have ha := Int.natCast_nonneg (a i)
    nlinarith [mul_nonneg ha (show (0 : ℤ) ≤ -α i - 1 by linarith)]
  rw [Finset.sum_neg_distrib] at hA
  linarith

theorem supp_zero {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) (n : ℤ) (α : Fin s → ℤ)
    (β : Fin t → ℤ) (hn : n < (∑ j, (b j : ℤ)) - c) : seriesZero a b c n α β = 0 := by
  show (if n = linForm a b α β - c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, β j < 0) then (-1 : ℤ) ^ t else 0) = 0
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  have := linZ_ge a b α β h2 h3
  linarith

theorem supp_infty {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) (n : ℤ) (α : Fin s → ℤ)
    (β : Fin t → ℤ) (hn : -(∑ i, (a i : ℤ)) - c < n) : seriesInfty a b c n α β = 0 := by
  show (if n = linForm a b α β - c ∧ (∀ i, α i < 0) ∧ (∀ j, 0 ≤ β j) then (-1 : ℤ) ^ s else 0) = 0
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  have := linI_le a b α β h2 h3
  linarith

theorem bd_zero {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) : Bd 1 (seriesZero a b c) :=
  ⟨(∑ j, (b j : ℤ)) - c, fun n hn α β => supp_zero a b c n α β (by linarith)⟩

theorem bd_infty {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) :
    Bd (-1) (seriesInfty a b c) :=
  ⟨(∑ i, (a i : ℤ)) + c, fun n hn α β => supp_infty a b c n α β (by linarith)⟩

/-! ### Residues -/

theorem negpow (s : ℕ) (hs : 0 < s) : -((-1 : ℤ) ^ s) = (-1) ^ (s - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  simp [pow_succ]

theorem resZ {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) (α : Fin s → ℤ) (β : Fin t → ℤ) :
    resZero (seriesZero a b c) α β = (-1 : ℤ) ^ t * hilbHt a b c α β := by
  show (if (0 : ℤ) = linForm a b α β - c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, β j < 0) then (-1 : ℤ) ^ t
      else 0) =
    (-1 : ℤ) ^ t * (if linForm a b α β = c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, β j < 0) then 1 else 0)
  rw [mul_ite, mul_one, mul_zero]
  exact ite_iff _ _ ⟨fun h => ⟨by linarith [h.1], h.2⟩, fun h => ⟨by linarith [h.1], h.2⟩⟩ _ _

theorem resI {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) (hs : 0 < s) (α : Fin s → ℤ)
    (β : Fin t → ℤ) :
    resInfty (seriesInfty a b c) α β = (-1 : ℤ) ^ (s - 1) * hilbHs a b c α β := by
  show -(if (0 : ℤ) = linForm a b α β - c ∧ (∀ i, α i < 0) ∧ (∀ j, 0 ≤ β j) then (-1 : ℤ) ^ s
      else 0) =
    (-1 : ℤ) ^ (s - 1) * (if linForm a b α β = c ∧ (∀ i, α i < 0) ∧ (∀ j, 0 ≤ β j) then 1 else 0)
  by_cases h : (0 : ℤ) = linForm a b α β - c ∧ (∀ i, α i < 0) ∧ (∀ j, 0 ≤ β j)
  · have h' : linForm a b α β = c ∧ (∀ i, α i < 0) ∧ (∀ j, 0 ≤ β j) := ⟨by linarith [h.1], h.2⟩
    rw [if_pos h, if_pos h', mul_one, negpow s hs]
  · have h' : ¬ (linForm a b α β = c ∧ (∀ i, α i < 0) ∧ (∀ j, 0 ≤ β j)) := fun hh =>
      h ⟨by linarith [hh.1], hh.2⟩
    rw [if_neg h, if_neg h', mul_zero, neg_zero]

theorem hilbHt_zero {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (hc : c < ∑ j, (b j : ℤ)) (α : Fin s → ℤ) (β : Fin t → ℤ) : hilbHt a b c α β = 0 := by
  show (if linForm a b α β = c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, β j < 0) then (1 : ℤ) else 0) = 0
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  have := linZ_ge a b α β h2 h3
  linarith

theorem hilbHs_zero {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ)
    (hc : -(∑ i, (a i : ℤ)) < c) (α : Fin s → ℤ) (β : Fin t → ℤ) : hilbHs a b c α β = 0 := by
  show (if linForm a b α β = c ∧ (∀ i, α i < 0) ∧ (∀ j, 0 ≤ β j) then (1 : ℤ) else 0) = 0
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  have := linI_le a b α β h2 h3
  linarith

theorem part3 {s t : ℕ} (a : Fin s → ℕ) (b : Fin t → ℕ) (c : ℤ) (hs : 0 < s) :
    (∀ α β, seriesAnn a b c 0 α β = hilbMc a b c α β) ∧
      (∀ α β, resZero (seriesZero a b c) α β = (-1 : ℤ) ^ t * hilbHt a b c α β) ∧
      (∀ α β, resInfty (seriesInfty a b c) α β = (-1 : ℤ) ^ (s - 1) * hilbHs a b c α β) ∧
      (c < ∑ j : Fin t, (b j : ℤ) →
        ∀ α β, resZero (seriesZero a b c) α β = 0 ∧ hilbHt a b c α β = 0) ∧
      (-(∑ i : Fin s, (a i : ℤ)) < c →
        ∀ α β, resInfty (seriesInfty a b c) α β = 0 ∧ hilbHs a b c α β = 0) ∧
      ((∀ α β, resZero (seriesZero a b c) α β = 0 ∧ resInfty (seriesInfty a b c) α β = 0) ↔
        (∀ α β, hilbHt a b c α β = 0 ∧ hilbHs a b c α β = 0)) := by
  have hu1 : ((-1 : ℤ) ^ t) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hu2 : ((-1 : ℤ) ^ (s - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨?_, resZ a b c, resI a b c hs, ?_, ?_, ?_⟩
  · intro α β
    show (if (0 : ℤ) = linForm a b α β - c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) then (1 : ℤ)
        else 0) =
      if linForm a b α β = c ∧ (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) then 1 else 0
    exact ite_iff _ _ ⟨fun h => ⟨by linarith [h.1], h.2⟩, fun h => ⟨by linarith [h.1], h.2⟩⟩ _ _
  · intro hc α β
    have h := hilbHt_zero a b c hc α β
    exact ⟨by rw [resZ, h, mul_zero], h⟩
  · intro hc α β
    have h := hilbHs_zero a b c hc α β
    exact ⟨by rw [resI a b c hs, h, mul_zero], h⟩
  · constructor
    · intro h α β
      obtain ⟨h1, h2⟩ := h α β
      rw [resZ] at h1
      rw [resI a b c hs] at h2
      exact ⟨(mul_eq_zero.mp h1).resolve_left hu1, (mul_eq_zero.mp h2).resolve_left hu2⟩
    · intro h α β
      obtain ⟨h1, h2⟩ := h α β
      exact ⟨by rw [resZ, h1, mul_zero], by rw [resI a b c hs, h2, mul_zero]⟩

/-! ### Multivariate version -/

/-- Multivariate product-form series. -/
def FM {k n : ℕ} (A : Fin k → Fin n → ℤ) (c : Fin k → ℤ) (W : Fin n → ℤ → ℤ) :
    (Fin k → ℤ) → (Fin n → ℤ) → ℤ :=
  fun m α => if ∀ r, m r = linFormMulti A α r - c r then ∏ j, W j (α j) else 0

/-- One-variable cone weight for a sign choice. -/
def Wf (bb : Bool) : ℤ → ℤ :=
  fun x => if (if bb then x < 0 else 0 ≤ x) then (if bb then (-1 : ℤ) else 1) else 0

theorem D_Wf (bb : Bool) : D (Wf bb) = fun x => if x = 0 then 1 else 0 := by
  cases bb
  · exact D_ge
  · exact D_lt

theorem linM_upd {k n : ℕ} (A : Fin k → Fin n → ℤ) (α : Fin n → ℤ) (j : Fin n) (r : Fin k) :
    linFormMulti A (Function.update α j (α j - 1)) r = linFormMulti A α r - A r j :=
  sum_upd (A r) α j

theorem LM {k n : ℕ} (A : Fin k → Fin n → ℤ) (c : Fin k → ℤ) (W : Fin n → ℤ → ℤ) (j : Fin n) :
    mulOneSubMulti A j (FM A c W) = FM A c (Function.update W j (D (W j))) := by
  funext m α
  show (if ∀ r, m r = linFormMulti A α r - c r then ∏ i, W i (α i) else 0) -
      (if ∀ r, m r - A r j = linFormMulti A (Function.update α j (α j - 1)) r - c r then
        ∏ i, W i (Function.update α j (α j - 1) i) else 0) =
    if ∀ r, m r = linFormMulti A α r - c r then
      ∏ i, Function.update W j (D (W j)) i (α i) else 0
  by_cases h : ∀ r, m r = linFormMulti A α r - c r
  · have h' : ∀ r, m r - A r j = linFormMulti A (Function.update α j (α j - 1)) r - c r := by
      intro r
      rw [linM_upd, h r]
      ring
    rw [if_pos h, if_pos h', if_pos h, ← prod_upd]
  · have h' : ¬ ∀ r, m r - A r j = linFormMulti A (Function.update α j (α j - 1)) r - c r := by
      intro hh
      apply h
      intro r
      have := hh r
      rw [linM_upd] at this
      linarith
    rw [if_neg h, if_neg h', if_neg h, sub_zero]

theorem fold_FM {k n : ℕ} (A : Fin k → Fin n → ℤ) (c : Fin k → ℤ) (l : List (Fin n))
    (hl : l.Nodup) (W : Fin n → ℤ → ℤ) :
    l.foldl (fun acc j => mulOneSubMulti A j acc) (FM A c W) =
      FM A c (fun i => if i ∈ l then D (W i) else W i) := by
  induction l generalizing W with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, LM, ih (List.nodup_cons.mp hl).2]
    congr 1
    funext q
    by_cases hq : q = i
    · subst hq
      simp [(List.nodup_cons.mp hl).1]
    · simp [Function.update_of_ne hq, hq]

theorem signlist {n : ℕ} (σ : Fin n → Bool) (l : List (Fin n)) :
    (l.map (fun j => if σ j then (-1 : ℤ) else 1)).prod = (-1) ^ (l.countP σ) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.countP_cons]
    cases hσ : σ j
    · simp
    · simp [pow_succ]

theorem prodσ {n : ℕ} (σ : Fin n → Bool) (α : Fin n → ℤ) :
    ∏ j, Wf (σ j) (α j) =
      if (∀ j, if σ j then α j < 0 else 0 ≤ α j) then
        (-1 : ℤ) ^ ((List.finRange n).countP σ) else 0 := by
  show ∏ j, (if (if σ j then α j < 0 else 0 ≤ α j) then (if σ j then (-1 : ℤ) else 1) else 0) = _
  by_cases h : ∀ j, if σ j then α j < 0 else 0 ≤ α j
  · have e : ∀ j ∈ Finset.univ,
        (if (if σ j then α j < 0 else 0 ≤ α j) then (if σ j then (-1 : ℤ) else 1) else 0) =
          (if σ j then (-1 : ℤ) else 1) := fun j _ => if_pos (h j)
    rw [if_pos h, Finset.prod_congr rfl e, Fin.prod_univ_def]
    exact signlist σ _
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem seriesMulti_eq {k n : ℕ} (A : Fin k → Fin n → ℤ) (c : Fin k → ℤ) (σ : Fin n → Bool) :
    seriesMulti A c σ = FM A c (fun j => Wf (σ j)) := by
  funext m α
  show (if (∀ r, m r = linFormMulti A α r - c r) ∧ (∀ j, if σ j then α j < 0 else 0 ≤ α j) then
      (-1 : ℤ) ^ ((List.finRange n).countP σ) else 0) =
    if ∀ r, m r = linFormMulti A α r - c r then ∏ j, Wf (σ j) (α j) else 0
  rw [prodσ, ite2]

theorem FM_delta {k n : ℕ} (A : Fin k → Fin n → ℤ) (c : Fin k → ℤ) :
    FM A c (fun _ x => if x = 0 then 1 else 0) = monomialZMulti (fun r => -c r) := by
  funext m α
  show (if ∀ r, m r = linFormMulti A α r - c r then ∏ j, (if α j = 0 then (1 : ℤ) else 0)
      else 0) =
    if (∀ r, m r = -c r) ∧ (∀ j, α j = 0) then 1 else 0
  have hA : ∏ j, (if α j = 0 then (1 : ℤ) else 0) = if ∀ j, α j = 0 then (1 : ℤ) ^ n else 0 :=
    prodP (fun x => x = 0) 1 α
  rw [hA]
  by_cases h2 : ∀ j, α j = 0
  · have hl : ∀ r, linFormMulti A α r = 0 := fun r => by
      unfold linFormMulti
      simp [h2]
    rw [if_pos h2, one_pow]
    exact ite_iff _ _ ⟨fun h => ⟨fun r => by rw [h r, hl r]; ring, h2⟩,
      fun h r => by rw [h.1 r, hl r]; ring⟩ _ _
  · have h3 : ¬ ((∀ r, m r = -c r) ∧ (∀ j, α j = 0)) := fun hh => h2 hh.2
    rw [if_neg h2, if_neg h3]
    simp

theorem denomMulti {k n : ℕ} (A : Fin k → Fin n → ℤ) (c : Fin k → ℤ) (σ : Fin n → Bool) :
    mulDenomMulti A (seriesMulti A c σ) = monomialZMulti (fun r => -c r) := by
  unfold mulDenomMulti
  rw [seriesMulti_eq, fold_FM A c _ (List.nodup_finRange n)]
  have e : (fun i => if i ∈ List.finRange n then D (Wf (σ i)) else Wf (σ i)) =
      fun _ x => if x = 0 then 1 else 0 := by
    funext i
    rw [if_pos (List.mem_finRange i), D_Wf]
  rw [e]
  exact FM_delta A c

theorem multi_const {k n : ℕ} (A : Fin k → Fin n → ℤ) (c : Fin k → ℤ) (σ : Fin n → Bool)
    (α : Fin n → ℤ) :
    seriesMulti A c σ (fun _ => 0) α =
      (-1 : ℤ) ^ ((List.finRange n).countP σ) * hilbConeMulti A c σ α := by
  show (if (∀ r, (0 : ℤ) = linFormMulti A α r - c r) ∧
      (∀ j, if σ j then α j < 0 else 0 ≤ α j) then
      (-1 : ℤ) ^ ((List.finRange n).countP σ) else 0) =
    (-1 : ℤ) ^ ((List.finRange n).countP σ) *
      (if (∀ r, linFormMulti A α r = c r) ∧ (∀ j, if σ j then α j < 0 else 0 ≤ α j) then 1
        else 0)
  rw [mul_ite, mul_one, mul_zero]
  exact ite_iff _ _ ⟨fun h => ⟨fun r => by linarith [h.1 r], h.2⟩,
    fun h => ⟨fun r => by linarith [h.1 r], h.2⟩⟩ _ _

end OMA.P_mo_446642

/-- Each series has product-form coefficients on the hyperplane n = linForm - c, so every denominator factor acts as a one-variable backward difference turning each factor into a delta; uniqueness follows since each factor is injective on z-bounded series. -/
theorem OMA.solution : type_of% @OMA.S_mo_446642.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t a b c
    exact ⟨OMA.P_mo_446642.denomAnn a b c, OMA.P_mo_446642.denomZero a b c,
      OMA.P_mo_446642.denomInfty a b c⟩
  · intro s t a b c ha hb
    refine ⟨fun n α β hn => OMA.P_mo_446642.supp_zero a b c n α β hn, ?_,
      fun n α β hn => OMA.P_mo_446642.supp_infty a b c n α β hn, ?_⟩
    · intro F hbd hF
      obtain ⟨N₀, hN₀⟩ := hbd
      exact OMA.P_mo_446642.uniq a b ha hb (Or.inl rfl) F _
        ⟨N₀, fun n hn => hN₀ n (by linarith)⟩ (OMA.P_mo_446642.bd_zero a b c)
        (hF.trans (OMA.P_mo_446642.denomZero a b c).symm)
    · intro F hbd hF
      obtain ⟨N₁, hN₁⟩ := hbd
      exact OMA.P_mo_446642.uniq a b ha hb (Or.inr rfl) F _
        ⟨-N₁, fun n hn => hN₁ n (by linarith)⟩ (OMA.P_mo_446642.bd_infty a b c)
        (hF.trans (OMA.P_mo_446642.denomInfty a b c).symm)
  · intro s t a b c hs
    exact OMA.P_mo_446642.part3 a b c hs
  · intro k n A c σ
    exact ⟨OMA.P_mo_446642.denomMulti A c σ, fun α => OMA.P_mo_446642.multi_const A c σ α⟩
