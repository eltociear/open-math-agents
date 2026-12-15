import OMAStatements.S_mo_431902

namespace OMA.P_mo_431902

open OMA.S_mo_431902

theorem d_vanish (n : Nat) (SS : SpectralSequence) (r : Nat) (hr : 2 ≤ r)
    (hc : RowConcentrated SS r (2 * (n : Int))) :
    ∀ p q (x : SS.E r p q), SS.d r p q x = SS.zero r (p + (r : Int)) (q + 1 - (r : Int)) := by
  intro p q x
  by_cases hq : q = 2 * (n : Int)
  · apply hc
    omega
  · rw [hc p q hq x]
    exact SS.d_zero r p q

def step (n : Nat) (SS : SpectralSequence) (r : Nat) (hr : 2 ≤ r)
    (hc : RowConcentrated SS r (2 * (n : Int))) (p q : Int) :
    Iso (SS.E r p q) (SS.E (r + 1) p q) :=
  SS.pageStep r p q (p - r) (q - 1 + r) hr (by omega) (by omega)
    (d_vanish n SS r hr hc p q) (d_vanish n SS r hr hc (p - r) (q - 1 + r))

theorem part1 (n : Nat) (SS : SpectralSequence) (h2 : RowConcentrated SS 2 (2 * (n : Int))) :
    ∀ r, 2 ≤ r → RowConcentrated SS r (2 * (n : Int)) ∧
      (∀ p q, Nonempty (Iso (SS.E 2 p q) (SS.E r p q))) := by
  intro r hr
  obtain ⟨k, rfl⟩ : ∃ k, r = 2 + k := ⟨r - 2, by omega⟩
  clear hr
  induction k with
  | zero => exact ⟨h2, fun p q => ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩⟩
  | succ k ih =>
    have hr : 2 ≤ 2 + k := by omega
    show RowConcentrated SS (2 + k + 1) (2 * (n : Int)) ∧
      ∀ p q, Nonempty (Iso (SS.E 2 p q) (SS.E (2 + k + 1) p q))
    generalize 2 + k = r at ih hr ⊢
    obtain ⟨hc, hiso⟩ := ih
    refine ⟨?_, ?_⟩
    · intro p q hq x
      let e := step n SS r hr hc p q
      have h1 : e.invFun x = SS.zero r p q := hc p q hq _
      have h2' : e.invFun (SS.zero (r + 1) p q) = SS.zero r p q := hc p q hq _
      rw [← e.right_inv x, ← e.right_inv (SS.zero (r + 1) p q), h1, h2']
    · intro p q
      obtain ⟨a⟩ := hiso p q
      let e := step n SS r hr hc p q
      exact ⟨⟨fun z => e.toFun (a.toFun z), fun z => a.invFun (e.invFun z),
        fun z => by simp only [e.left_inv, a.left_inv],
        fun z => by simp only [a.right_inv, e.right_inv]⟩⟩

end OMA.P_mo_431902

open OMA.S_mo_431902 in
/-- Part 1 by induction on pages using pageStep (all differentials vanish because the target row
differs); part 2 from pairing injectivity and the adjunction identities; part 3 by unfolding the
`if`-defined types. -/
theorem OMA.solution : type_of% @OMA.S_mo_431902.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n SS h2 r hr
    obtain ⟨hc, hiso⟩ := OMA.P_mo_431902.part1 n SS h2 r hr
    exact ⟨hc, OMA.P_mo_431902.d_vanish n SS r hr hc, hiso⟩
  · intro n D p
    constructor
    · intro c
      apply D.pairB_inj
      intro α
      rw [← D.adj_s, ← D.adj_f, D.fShriek_sStar]
    · intro γ
      apply D.pairE_inj
      intro γ'
      rw [← D.adj_f, ← D.adj_s, D.sStar_fShriek]
  · intro n hn
    have h0 : (2 * (n : Int)) ≠ 0 := by omega
    constructor
    · intro g
      have hC : BMCn n (2 * (n : Int)) = Int := by simp [BMCn]
      refine ⟨cast hC.symm 0, cast hC.symm 1, ?_, ?_⟩
      · intro h
        have := congrArg (cast hC) h
        simp at this
      · have hP : BMPoint (2 * (n : Int)) = Unit := by simp [BMPoint, h0]
        have hs : ∀ a b : BMPoint (2 * (n : Int)), a = b := by
          rw [hP]; intro a b; rfl
        exact hs _ _
    · have hC : BMCn n (2 * (n : Int)) = Int := by simp [BMCn]
      have hP : BMPoint 0 = Int := by simp [BMPoint]
      rw [hC, hP]
      exact ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩⟩
