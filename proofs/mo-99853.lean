import OMAStatements.S_mo_99853
import Mathlib

open OMA.S_mo_99853 in
/-- Rank induction throughout: the fuel-bounded expansions are fuel-stable above the rank, so a generic rank induction matches the resource predicates with cost-free winning; determinacy, monotonicity, reachability bounds, and the chain thresholds are direct inductions. -/
theorem OMA.solution : type_of% @OMA.S_mo_99853.main := by
  have chain : ∀ (B m k : Nat) (hm : 2 * m + 1 < 2 * B + 2),
      LeftWinsBurned (chainGame B) ⟨2 * m + 1, hm⟩ k 0 ↔ m + 1 ≤ k := by
    intro B m
    induction m with
    | zero =>
      intro k hm
      rw [LeftWinsBurned]
      have hl : (chainGame B).leftMoves ⟨2 * 0 + 1, hm⟩ = [(⟨0, by omega⟩, 1)] := by
        simp [chainGame]
      have hr : (chainGame B).rightMoves ⟨0, by omega⟩ = [] := by
        simp [chainGame]
      constructor
      · rintro ⟨v, c, hmem, hc, -⟩
        rw [hl, List.mem_singleton] at hmem
        simp only [Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        omega
      · intro hk
        refine ⟨_, _, hl ▸ List.mem_singleton_self _, by omega, fun w d hm' _ => ?_⟩
        rw [hr] at hm'
        cases hm'
    | succ m ih =>
      intro k hm
      rw [LeftWinsBurned]
      have hl : (chainGame B).leftMoves ⟨2 * (m + 1) + 1, hm⟩ =
          [(⟨2 * (m + 1), by omega⟩, 1)] := by
        simp [chainGame]
      have hr : (chainGame B).rightMoves ⟨2 * (m + 1), by omega⟩ =
          [(⟨2 * m + 1, by omega⟩, 0)] := by
        simp [chainGame]
        rw [if_pos (Fin.pos_iff_ne_zero.mpr (by intro h; have := congrArg Fin.val h; simp at this))]
        congr 2
      constructor
      · rintro ⟨v, c, hmem, hc, h⟩
        rw [hl, List.mem_singleton] at hmem
        simp only [Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        have h' := h _ _ (hr ▸ List.mem_singleton_self _) le_rfl
        rw [Nat.sub_zero] at h'
        have := (ih (k - 1) (by omega)).mp h'
        omega
      · intro hk
        refine ⟨_, _, hl ▸ List.mem_singleton_self _, by omega, fun w d hm' hd => ?_⟩
        rw [hr, List.mem_singleton] at hm'
        simp only [Prod.mk.injEq] at hm'
        obtain ⟨rfl, rfl⟩ := hm'
        rw [Nat.sub_zero]
        exact (ih (k - 1) (by omega)).mpr (by omega)
  have lwg : ∀ l r, LeftWinsGame (Game.mk l r) ↔
      ∃ gl gr, Game.mk gl gr ∈ l ∧ ∀ g' ∈ gr, LeftWinsGame g' := by
    intro l r
    constructor
    · intro h
      cases h with
      | intro h1 h2 => exact ⟨_, _, h1, h2⟩
    · rintro ⟨gl, gr, h1, h2⟩
      exact LeftWinsGame.intro h1 h2
  have rwg : ∀ l r, RightWinsGame (Game.mk l r) ↔
      ∃ gl gr, Game.mk gl gr ∈ r ∧ ∀ g' ∈ gl, RightWinsGame g' := by
    intro l r
    constructor
    · intro h
      cases h with
      | intro h1 h2 => exact ⟨_, _, h1, h2⟩
    · rintro ⟨gl, gr, h1, h2⟩
      exact RightWinsGame.intro h1 h2
  have genL : ∀ {σ : Type} (rk : σ → ℕ) (Lf Rt : σ → List σ) (R : σ → Game) (K : ℕ),
      (∀ s, ∀ t ∈ Lf s, rk t < rk s) → (∀ s, ∀ t ∈ Rt s, rk t < rk s) →
      (∀ s, rk s ≤ K → R s = Game.mk ((Lf s).map R) ((Rt s).map R)) →
      ∀ W : σ → Prop, (∀ s, W s ↔ ∃ t ∈ Lf s, ∀ t' ∈ Rt t, W t') →
      ∀ s, rk s ≤ K → (W s ↔ LeftWinsGame (R s)) := by
    intro σ rk Lf Rt R K hL hR hEq W hW
    have key : ∀ n, ∀ s, rk s < n → rk s ≤ K → (W s ↔ LeftWinsGame (R s)) := by
      intro n
      induction n with
      | zero => intro s h; omega
      | succ n ih =>
        intro s hs hK
        rw [hW s, hEq s hK, lwg]
        constructor
        · rintro ⟨t, ht, h⟩
          have h2 := hL s t ht
          refine ⟨_, _, List.mem_map.mpr ⟨t, ht, hEq t (by omega)⟩, ?_⟩
          intro g' hg'
          obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hg'
          have h1 := hR t t' ht'
          exact (ih t' (by omega) (by omega)).mp (h t' ht')
        · rintro ⟨gl, gr, hmem, h⟩
          obtain ⟨t, ht, heq⟩ := List.mem_map.mp hmem
          have h2 := hL s t ht
          rw [hEq t (by omega)] at heq
          obtain ⟨-, rfl⟩ := Game.mk.inj heq
          refine ⟨t, ht, fun t' ht' => ?_⟩
          have h1 := hR t t' ht'
          exact (ih t' (by omega) (by omega)).mpr (h _ (List.mem_map.mpr ⟨t', ht', rfl⟩))
    exact fun s hK => key _ s (Nat.lt_succ_self _) hK
  have genR : ∀ {σ : Type} (rk : σ → ℕ) (Lf Rt : σ → List σ) (R : σ → Game) (K : ℕ),
      (∀ s, ∀ t ∈ Lf s, rk t < rk s) → (∀ s, ∀ t ∈ Rt s, rk t < rk s) →
      (∀ s, rk s ≤ K → R s = Game.mk ((Lf s).map R) ((Rt s).map R)) →
      ∀ W : σ → Prop, (∀ s, W s ↔ ∃ t ∈ Rt s, ∀ t' ∈ Lf t, W t') →
      ∀ s, rk s ≤ K → (W s ↔ RightWinsGame (R s)) := by
    intro σ rk Lf Rt R K hL hR hEq W hW
    have key : ∀ n, ∀ s, rk s < n → rk s ≤ K → (W s ↔ RightWinsGame (R s)) := by
      intro n
      induction n with
      | zero => intro s h; omega
      | succ n ih =>
        intro s hs hK
        rw [hW s, hEq s hK, rwg]
        constructor
        · rintro ⟨t, ht, h⟩
          have h2 := hR s t ht
          refine ⟨_, _, List.mem_map.mpr ⟨t, ht, hEq t (by omega)⟩, ?_⟩
          intro g' hg'
          obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hg'
          have h1 := hL t t' ht'
          exact (ih t' (by omega) (by omega)).mp (h t' ht')
        · rintro ⟨gl, gr, hmem, h⟩
          obtain ⟨t, ht, heq⟩ := List.mem_map.mp hmem
          have h2 := hR s t ht
          rw [hEq t (by omega)] at heq
          obtain ⟨rfl, -⟩ := Game.mk.inj heq
          refine ⟨t, ht, fun t' ht' => ?_⟩
          have h1 := hL t t' ht'
          exact (ih t' (by omega) (by omega)).mpr (h _ (List.mem_map.mpr ⟨t', ht', rfl⟩))
    exact fun s hK => key _ s (Nat.lt_succ_self _) hK
  -- membership in the legal-move lists
  have memLB : ∀ {V : Type} (G : ResourceGame V) u bL bR x,
      x ∈ legalLeftBurned G u bL bR ↔
        ∃ v c, (v, c) ∈ G.leftMoves u ∧ c ≤ bL ∧ x = (v, bL - c, bR) := by
    intro V G u bL bR x
    simp only [legalLeftBurned, List.mem_filterMap]
    constructor
    · rintro ⟨⟨v, c⟩, hm, he⟩
      dsimp only at he
      by_cases hc : c ≤ bL
      · rw [if_pos hc] at he
        exact ⟨v, c, hm, hc, (Option.some.inj he).symm⟩
      · rw [if_neg hc] at he
        cases he
    · rintro ⟨v, c, hm, hc, rfl⟩
      exact ⟨(v, c), hm, by dsimp only; rw [if_pos hc]⟩
  have memRB : ∀ {V : Type} (G : ResourceGame V) u bL bR x,
      x ∈ legalRightBurned G u bL bR ↔
        ∃ v c, (v, c) ∈ G.rightMoves u ∧ c ≤ bR ∧ x = (v, bL, bR - c) := by
    intro V G u bL bR x
    simp only [legalRightBurned, List.mem_filterMap]
    constructor
    · rintro ⟨⟨v, c⟩, hm, he⟩
      dsimp only at he
      by_cases hc : c ≤ bR
      · rw [if_pos hc] at he
        exact ⟨v, c, hm, hc, (Option.some.inj he).symm⟩
      · rw [if_neg hc] at he
        cases he
    · rintro ⟨v, c, hm, hc, rfl⟩
      exact ⟨(v, c), hm, by dsimp only; rw [if_pos hc]⟩
  have memLT : ∀ {V : Type} (G : ResourceGame V) u bL bR x,
      x ∈ legalLeftTransfer G u bL bR ↔
        ∃ v c, (v, c) ∈ G.leftMoves u ∧ c ≤ bL ∧ x = (v, bL - c, bR + c) := by
    intro V G u bL bR x
    simp only [legalLeftTransfer, List.mem_filterMap]
    constructor
    · rintro ⟨⟨v, c⟩, hm, he⟩
      dsimp only at he
      by_cases hc : c ≤ bL
      · rw [if_pos hc] at he
        exact ⟨v, c, hm, hc, (Option.some.inj he).symm⟩
      · rw [if_neg hc] at he
        cases he
    · rintro ⟨v, c, hm, hc, rfl⟩
      exact ⟨(v, c), hm, by dsimp only; rw [if_pos hc]⟩
  have memRT : ∀ {V : Type} (G : ResourceGame V) u bL bR x,
      x ∈ legalRightTransfer G u bL bR ↔
        ∃ v c, (v, c) ∈ G.rightMoves u ∧ c ≤ bR ∧ x = (v, bL + c, bR - c) := by
    intro V G u bL bR x
    simp only [legalRightTransfer, List.mem_filterMap]
    constructor
    · rintro ⟨⟨v, c⟩, hm, he⟩
      dsimp only at he
      by_cases hc : c ≤ bR
      · rw [if_pos hc] at he
        exact ⟨v, c, hm, hc, (Option.some.inj he).symm⟩
      · rw [if_neg hc] at he
        cases he
    · rintro ⟨v, c, hm, hc, rfl⟩
      exact ⟨(v, c), hm, by dsimp only; rw [if_pos hc]⟩
  have nilL : ∀ {V : Type} (G : ResourceGame V) u, G.rank u = 0 → G.leftMoves u = [] := by
    intro V G u h
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨v, c⟩ hm
    have := G.left_rank u v c hm
    omega
  have nilR : ∀ {V : Type} (G : ResourceGame V) u, G.rank u = 0 → G.rightMoves u = [] := by
    intro V G u h
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨v, c⟩ hm
    have := G.right_rank u v c hm
    omega
  -- fuel stability
  have stabB : ∀ {V : Type} (G : ResourceGame V) k u bL bR, G.rank u ≤ k →
      reduceBurnedAux G k u bL bR = reduceBurnedAux G (k + 1) u bL bR := by
    intro V G k
    induction k with
    | zero =>
      intro u bL bR h
      have h0 : G.rank u = 0 := by omega
      show Game.mk [] [] = Game.mk _ _
      simp [legalLeftBurned, legalRightBurned, nilL G u h0, nilR G u h0]
    | succ k ih =>
      intro u bL bR h
      show Game.mk _ _ = Game.mk _ _
      congr 1
      · apply List.map_congr_left
        rintro ⟨v, a, b⟩ hm
        obtain ⟨v', c, hm', -, he⟩ := (memLB G u bL bR _).mp hm
        have := G.left_rank u v' c hm'
        cases he
        exact ih _ _ _ (by omega)
      · apply List.map_congr_left
        rintro ⟨v, a, b⟩ hm
        obtain ⟨v', c, hm', -, he⟩ := (memRB G u bL bR _).mp hm
        have := G.right_rank u v' c hm'
        cases he
        exact ih _ _ _ (by omega)
  have stabT : ∀ {V : Type} (G : ResourceGame V) k u bL bR, G.rank u ≤ k →
      reduceTransferAux G k u bL bR = reduceTransferAux G (k + 1) u bL bR := by
    intro V G k
    induction k with
    | zero =>
      intro u bL bR h
      have h0 : G.rank u = 0 := by omega
      show Game.mk [] [] = Game.mk _ _
      simp [legalLeftTransfer, legalRightTransfer, nilL G u h0, nilR G u h0]
    | succ k ih =>
      intro u bL bR h
      show Game.mk _ _ = Game.mk _ _
      congr 1
      · apply List.map_congr_left
        rintro ⟨v, a, b⟩ hm
        obtain ⟨v', c, hm', -, he⟩ := (memLT G u bL bR _).mp hm
        have := G.left_rank u v' c hm'
        cases he
        exact ih _ _ _ (by omega)
      · apply List.map_congr_left
        rintro ⟨v, a, b⟩ hm
        obtain ⟨v', c, hm', -, he⟩ := (memRT G u bL bR _).mp hm
        have := G.right_rank u v' c hm'
        cases he
        exact ih _ _ _ (by omega)
  have eqB : ∀ {V : Type} (G : ResourceGame V) (K : ℕ) (s : V × ℕ × ℕ), G.rank s.1 ≤ K →
      reduceBurnedAux G K s.1 s.2.1 s.2.2 = Game.mk
        ((legalLeftBurned G s.1 s.2.1 s.2.2).map fun t => reduceBurnedAux G K t.1 t.2.1 t.2.2)
        ((legalRightBurned G s.1 s.2.1 s.2.2).map fun t => reduceBurnedAux G K t.1 t.2.1 t.2.2) := by
    intro V G K s h
    rw [stabB G K _ _ _ h]
    show Game.mk _ _ = Game.mk _ _
    congr 1 <;> (apply List.map_congr_left; rintro ⟨v, a, b⟩ _; rfl)
  have eqT : ∀ {V : Type} (G : ResourceGame V) (K : ℕ) (s : V × ℕ × ℕ), G.rank s.1 ≤ K →
      reduceTransferAux G K s.1 s.2.1 s.2.2 = Game.mk
        ((legalLeftTransfer G s.1 s.2.1 s.2.2).map fun t => reduceTransferAux G K t.1 t.2.1 t.2.2)
        ((legalRightTransfer G s.1 s.2.1 s.2.2).map fun t => reduceTransferAux G K t.1 t.2.1 t.2.2) := by
    intro V G K s h
    rw [stabT G K _ _ _ h]
    show Game.mk _ _ = Game.mk _ _
    congr 1 <;> (apply List.map_congr_left; rintro ⟨v, a, b⟩ _; rfl)
  -- rank decrease along legal lists
  have rkLB : ∀ {V : Type} (G : ResourceGame V) (s : V × ℕ × ℕ),
      ∀ t ∈ legalLeftBurned G s.1 s.2.1 s.2.2, G.rank t.1 < G.rank s.1 := by
    intro V G s t ht
    obtain ⟨v, c, hm, -, rfl⟩ := (memLB G _ _ _ _).mp ht
    exact G.left_rank _ v c hm
  have rkRB : ∀ {V : Type} (G : ResourceGame V) (s : V × ℕ × ℕ),
      ∀ t ∈ legalRightBurned G s.1 s.2.1 s.2.2, G.rank t.1 < G.rank s.1 := by
    intro V G s t ht
    obtain ⟨v, c, hm, -, rfl⟩ := (memRB G _ _ _ _).mp ht
    exact G.right_rank _ v c hm
  have rkLT : ∀ {V : Type} (G : ResourceGame V) (s : V × ℕ × ℕ),
      ∀ t ∈ legalLeftTransfer G s.1 s.2.1 s.2.2, G.rank t.1 < G.rank s.1 := by
    intro V G s t ht
    obtain ⟨v, c, hm, -, rfl⟩ := (memLT G _ _ _ _).mp ht
    exact G.left_rank _ v c hm
  have rkRT : ∀ {V : Type} (G : ResourceGame V) (s : V × ℕ × ℕ),
      ∀ t ∈ legalRightTransfer G s.1 s.2.1 s.2.2, G.rank t.1 < G.rank s.1 := by
    intro V G s t ht
    obtain ⟨v, c, hm, -, rfl⟩ := (memRT G _ _ _ _).mp ht
    exact G.right_rank _ v c hm
  -- unfolding the resource predicates
  have unfLB : ∀ {V : Type} (G : ResourceGame V) (s : V × ℕ × ℕ),
      LeftWinsBurned G s.1 s.2.1 s.2.2 ↔ ∃ t ∈ legalLeftBurned G s.1 s.2.1 s.2.2,
        ∀ t' ∈ legalRightBurned G t.1 t.2.1 t.2.2, LeftWinsBurned G t'.1 t'.2.1 t'.2.2 := by
    rintro V G ⟨u, bL, bR⟩
    dsimp only
    rw [LeftWinsBurned]
    constructor
    · rintro ⟨v, c, hm, hc, h⟩
      refine ⟨(v, bL - c, bR), (memLB G _ _ _ _).mpr ⟨v, c, hm, hc, rfl⟩, ?_⟩
      intro t' ht'
      obtain ⟨w, d, hm', hd, rfl⟩ := (memRB G _ _ _ _).mp ht'
      exact h w d hm' hd
    · rintro ⟨t, ht, h⟩
      obtain ⟨v, c, hm, hc, rfl⟩ := (memLB G _ _ _ _).mp ht
      exact ⟨v, c, hm, hc, fun w d hm' hd => h _ ((memRB G _ _ _ _).mpr ⟨w, d, hm', hd, rfl⟩)⟩
  have unfRB : ∀ {V : Type} (G : ResourceGame V) (s : V × ℕ × ℕ),
      RightWinsBurned G s.1 s.2.1 s.2.2 ↔ ∃ t ∈ legalRightBurned G s.1 s.2.1 s.2.2,
        ∀ t' ∈ legalLeftBurned G t.1 t.2.1 t.2.2, RightWinsBurned G t'.1 t'.2.1 t'.2.2 := by
    rintro V G ⟨u, bL, bR⟩
    dsimp only
    rw [RightWinsBurned]
    constructor
    · rintro ⟨v, c, hm, hc, h⟩
      refine ⟨(v, bL, bR - c), (memRB G _ _ _ _).mpr ⟨v, c, hm, hc, rfl⟩, ?_⟩
      intro t' ht'
      obtain ⟨w, d, hm', hd, rfl⟩ := (memLB G _ _ _ _).mp ht'
      exact h w d hm' hd
    · rintro ⟨t, ht, h⟩
      obtain ⟨v, c, hm, hc, rfl⟩ := (memRB G _ _ _ _).mp ht
      exact ⟨v, c, hm, hc, fun w d hm' hd => h _ ((memLB G _ _ _ _).mpr ⟨w, d, hm', hd, rfl⟩)⟩
  have unfLT : ∀ {V : Type} (G : ResourceGame V) (s : V × ℕ × ℕ),
      LeftWinsTransfer G s.1 s.2.1 s.2.2 ↔ ∃ t ∈ legalLeftTransfer G s.1 s.2.1 s.2.2,
        ∀ t' ∈ legalRightTransfer G t.1 t.2.1 t.2.2, LeftWinsTransfer G t'.1 t'.2.1 t'.2.2 := by
    rintro V G ⟨u, bL, bR⟩
    dsimp only
    rw [LeftWinsTransfer]
    constructor
    · rintro ⟨v, c, hm, hc, h⟩
      refine ⟨(v, bL - c, bR + c), (memLT G _ _ _ _).mpr ⟨v, c, hm, hc, rfl⟩, ?_⟩
      intro t' ht'
      obtain ⟨w, d, hm', hd, rfl⟩ := (memRT G _ _ _ _).mp ht'
      exact h w d hm' hd
    · rintro ⟨t, ht, h⟩
      obtain ⟨v, c, hm, hc, rfl⟩ := (memLT G _ _ _ _).mp ht
      exact ⟨v, c, hm, hc, fun w d hm' hd => h _ ((memRT G _ _ _ _).mpr ⟨w, d, hm', hd, rfl⟩)⟩
  have unfRT : ∀ {V : Type} (G : ResourceGame V) (s : V × ℕ × ℕ),
      RightWinsTransfer G s.1 s.2.1 s.2.2 ↔ ∃ t ∈ legalRightTransfer G s.1 s.2.1 s.2.2,
        ∀ t' ∈ legalLeftTransfer G t.1 t.2.1 t.2.2, RightWinsTransfer G t'.1 t'.2.1 t'.2.2 := by
    rintro V G ⟨u, bL, bR⟩
    dsimp only
    rw [RightWinsTransfer]
    constructor
    · rintro ⟨v, c, hm, hc, h⟩
      refine ⟨(v, bL + c, bR - c), (memRT G _ _ _ _).mpr ⟨v, c, hm, hc, rfl⟩, ?_⟩
      intro t' ht'
      obtain ⟨w, d, hm', hd, rfl⟩ := (memLT G _ _ _ _).mp ht'
      exact h w d hm' hd
    · rintro ⟨t, ht, h⟩
      obtain ⟨v, c, hm, hc, rfl⟩ := (memRT G _ _ _ _).mp ht
      exact ⟨v, c, hm, hc, fun w d hm' hd => h _ ((memLT G _ _ _ _).mpr ⟨w, d, hm', hd, rfl⟩)⟩
  -- the four reductions with an arbitrary fuel bound K
  have thLB : ∀ {V : Type} (G : ResourceGame V) (K : ℕ) (s : V × ℕ × ℕ), G.rank s.1 ≤ K →
      (LeftWinsBurned G s.1 s.2.1 s.2.2 ↔ LeftWinsGame (reduceBurnedAux G K s.1 s.2.1 s.2.2)) :=
    by intro V G K; exact genL (σ := V × ℕ × ℕ) (fun s => G.rank s.1) _ _ (fun t => reduceBurnedAux G K t.1 t.2.1 t.2.2) K
        (rkLB G) (rkRB G) (eqB G K) (fun s => LeftWinsBurned G s.1 s.2.1 s.2.2) (unfLB G)
  have thRB : ∀ {V : Type} (G : ResourceGame V) (K : ℕ) (s : V × ℕ × ℕ), G.rank s.1 ≤ K →
      (RightWinsBurned G s.1 s.2.1 s.2.2 ↔ RightWinsGame (reduceBurnedAux G K s.1 s.2.1 s.2.2)) :=
    by intro V G K; exact genR (σ := V × ℕ × ℕ) (fun s => G.rank s.1) _ _ (fun t => reduceBurnedAux G K t.1 t.2.1 t.2.2) K
        (rkLB G) (rkRB G) (eqB G K) (fun s => RightWinsBurned G s.1 s.2.1 s.2.2) (unfRB G)
  have thLT : ∀ {V : Type} (G : ResourceGame V) (K : ℕ) (s : V × ℕ × ℕ), G.rank s.1 ≤ K →
      (LeftWinsTransfer G s.1 s.2.1 s.2.2 ↔
        LeftWinsGame (reduceTransferAux G K s.1 s.2.1 s.2.2)) :=
    by intro V G K; exact genL (σ := V × ℕ × ℕ) (fun s => G.rank s.1) _ _ (fun t => reduceTransferAux G K t.1 t.2.1 t.2.2) K
        (rkLT G) (rkRT G) (eqT G K) (fun s => LeftWinsTransfer G s.1 s.2.1 s.2.2) (unfLT G)
  have thRT : ∀ {V : Type} (G : ResourceGame V) (K : ℕ) (s : V × ℕ × ℕ), G.rank s.1 ≤ K →
      (RightWinsTransfer G s.1 s.2.1 s.2.2 ↔
        RightWinsGame (reduceTransferAux G K s.1 s.2.1 s.2.2)) :=
    by intro V G K; exact genR (σ := V × ℕ × ℕ) (fun s => G.rank s.1) _ _ (fun t => reduceTransferAux G K t.1 t.2.1 t.2.2) K
        (rkLT G) (rkRT G) (eqT G K) (fun s => RightWinsTransfer G s.1 s.2.1 s.2.2) (unfRT G)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V G u bL bR
    exact ⟨thLB G _ (u, bL, bR) le_rfl, thRB G _ (u, bL, bR) le_rfl,
      thLT G _ (u, bL, bR) le_rfl, thRT G _ (u, bL, bR) le_rfl⟩
  · intro V G u bL bR
    constructor
    · unfold reduceBurned
      have e := eqB G (G.rank u) (u, bL, bR) le_rfl
      dsimp only at e
      rw [e]
      show (∀ v c, (v, c) ∈ G.rightMoves u → c ≤ bR → LeftWinsBurned G v bL (bR - c)) ↔
        ∀ g ∈ _, LeftWinsGame g
      constructor
      · intro h g hg
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
        obtain ⟨v, c, hm, hc, rfl⟩ := (memRB G _ _ _ _).mp ht
        have := G.right_rank u v c hm
        exact (thLB G (G.rank u) (v, bL, bR - c) (by dsimp only; omega)).mp (h v c hm hc)
      · intro h v c hm hc
        have := G.right_rank u v c hm
        exact (thLB G (G.rank u) (v, bL, bR - c) (by dsimp only; omega)).mpr
          (h _ (List.mem_map.mpr ⟨(v, bL, bR - c), (memRB G _ _ _ _).mpr ⟨v, c, hm, hc, rfl⟩, rfl⟩))
    · have key : ∀ n, ∀ u bL bR, G.rank u < n →
          (LeftSecondWinsBurned G u bL bR ↔ ¬ RightWinsBurned G u bL bR) := by
        intro n
        induction n with
        | zero => intro u bL bR h; omega
        | succ n ih =>
          intro u bL bR hu
          unfold LeftSecondWinsBurned
          rw [RightWinsBurned]
          constructor
          · rintro h ⟨v, c, hm, hc, h2⟩
            have hv := h v c hm hc
            rw [LeftWinsBurned] at hv
            obtain ⟨w, d, hm', hd, h3⟩ := hv
            have r1 := G.right_rank u v c hm
            have r2 := G.left_rank v w d hm'
            exact (ih w (bL - d) (bR - c) (by omega)).mp h3 (h2 w d hm' hd)
          · intro h v c hm hc
            rw [LeftWinsBurned]
            by_contra hneg
            apply h
            refine ⟨v, c, hm, hc, fun w d hm' hd => ?_⟩
            by_contra hr
            apply hneg
            have r1 := G.right_rank u v c hm
            have r2 := G.left_rank v w d hm'
            exact ⟨w, d, hm', hd, (ih w (bL - d) (bR - c) (by omega)).mpr hr⟩
      exact key _ u bL bR (Nat.lt_succ_self _)
  · intro V G
    have key : ∀ n, ∀ u bL bL' bR bR', G.rank u < n → bL ≤ bL' → bR' ≤ bR →
        LeftWinsBurned G u bL bR → LeftWinsBurned G u bL' bR' := by
      intro n
      induction n with
      | zero => intro u bL bL' bR bR' h; omega
      | succ n ih =>
        intro u bL bL' bR bR' hu h1 h2 h
        rw [LeftWinsBurned] at h ⊢
        obtain ⟨v, c, hm, hc, h⟩ := h
        refine ⟨v, c, hm, by omega, fun w d hm' hd => ?_⟩
        have r1 := G.left_rank u v c hm
        have r2 := G.right_rank v w d hm'
        exact ih w (bL - c) (bL' - c) (bR - d) (bR' - d) (by omega) (by omega) (by omega)
          (h w d hm' (by omega))
    intro u bL bL' bR bR' h1 h2 h
    exact key _ u bL bL' bR bR' (Nat.lt_succ_self _) h1 h2 h
  · intro n G u v bL bR x y h
    have key : ∀ s t, ReachBurned G s t → t.2.1 ≤ s.2.1 ∧ t.2.2 ≤ s.2.2 := by
      intro s t hst
      induction hst with
      | refl s => exact ⟨le_rfl, le_rfl⟩
      | leftStep hm _ ih =>
        obtain ⟨v, c, -, -, he⟩ := (memLB G _ _ _ _).mp hm
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl, rfl⟩ := he
        dsimp only at ih ⊢
        omega
      | rightStep hm _ ih =>
        obtain ⟨v, c, -, -, he⟩ := (memRB G _ _ _ _).mp hm
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl, rfl⟩ := he
        dsimp only at ih ⊢
        omega
    exact key _ _ h
  · intro n G u v bL bR x y h
    have key : ∀ s t, ReachTransfer G s t → t.2.1 + t.2.2 = s.2.1 + s.2.2 := by
      intro s t hst
      induction hst with
      | refl s => rfl
      | leftStep hm _ ih =>
        obtain ⟨v, c, -, hc, he⟩ := (memLT G _ _ _ _).mp hm
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl, rfl⟩ := he
        dsimp only at ih ⊢
        omega
      | rightStep hm _ ih =>
        obtain ⟨v, c, -, hc, he⟩ := (memRT G _ _ _ _).mp hm
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl, rfl⟩ := he
        dsimp only at ih ⊢
        omega
    have := key _ _ h
    dsimp only at this
    omega
  · exact chain
