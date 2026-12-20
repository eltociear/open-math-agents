import OMAStatements.S_mo_294628

namespace OMA.P_mo_294628
open OMA.S_mo_294628

def resTo (D : Tower) (m : Nat) : ∀ k, D.C (m + k) → D.C m
  | 0, p => p
  | k+1, p => resTo D m k (D.res (m + k) p)

theorem resTo_val {D : Tower} (s : Section D) (m : Nat) : ∀ k, resTo D m k (s.val (m + k)) = s.val m
  | 0 => rfl
  | k+1 => by
    show resTo D m k (D.res (m + k) (s.val (m + k + 1))) = s.val m
    rw [s.compat]; exact resTo_val s m k

theorem resTo_op {D : Tower} (m : Nat) (U : D.C m → Prop) (hU : D.Op m U) :
    ∀ k, D.Op (m + k) (fun p => U (resTo D m k p))
  | 0 => hU
  | k+1 => D.cont (m + k) _ (resTo_op m U hU k)

theorem comb {D : Tower} {n m : Nat} {V : D.C n → Prop} {U : D.C m → Prop}
    (hV : D.Op n V) (hU : D.Op m U) :
    ∃ N W, D.Op N W ∧ ∀ s : Section D, W (s.val N) ↔ V (s.val n) ∧ U (s.val m) := by
  rcases Nat.le_total n m with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨n + k, fun p => V (resTo D n k p) ∧ U p, D.inter _ _ _ (resTo_op n V hV k) hU, ?_⟩
    intro s; show _ ∧ _ ↔ _; rw [resTo_val]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨m + k, fun p => V p ∧ U (resTo D m k p), D.inter _ _ _ hV (resTo_op m U hU k), ?_⟩
    intro s; show _ ∧ _ ↔ _; rw [resTo_val]

theorem listLevel {D : Tower} : ∀ L : List (Test D),
    ∃ N W, D.Op N W ∧ ∀ s : Section D, W (s.val N) ↔ passes s L
  | [] => ⟨0, fun _ => True, D.all 0, fun s => by simp [passes]⟩
  | t :: L => by
    obtain ⟨N, W, hW, hiff⟩ := listLevel L
    obtain ⟨N', W', hW', hiff'⟩ := comb t.op hW
    refine ⟨N', W', hW', fun s => ?_⟩
    rw [hiff', hiff]
    simp [passes]

end OMA.P_mo_294628

/-- Combine the finitely many tests of a basic limit-open set into one open set on a single level via iterated restriction, then apply levelwise density. -/
theorem OMA.solution : type_of% @OMA.S_mo_294628.main := by
  intro D A B j f hd W hWo ⟨x, hx⟩
  obtain ⟨L, hxL, hL⟩ := hWo x hx
  obtain ⟨N, V, hV, hiff⟩ := OMA.P_mo_294628.listLevel L
  obtain ⟨a, ha⟩ := hd N V hV ⟨_, (hiff (j x)).2 hxL⟩
  exact ⟨a, hL _ ((hiff _).1 ha)⟩
