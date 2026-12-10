import OMAStatements.S_mo_362427
import Mathlib

namespace Pre0Mo362427
open OMA.S_mo_362427

def C4 : SimpleGraph (Fin 4) where
  Adj i j := (i.val + j.val) % 2 = 1
  symm := ⟨fun i j h => by omega⟩
  loopless := ⟨fun i h => by omega⟩

instance : DecidableRel C4.Adj := fun i j => by unfold C4; exact inferInstance

theorem c4conn : C4.Connected := by
  have h : ∀ i : Fin 4, C4.Reachable 0 i := by
    have a01 : C4.Adj 0 1 := by decide
    have a12 : C4.Adj 1 2 := by decide
    have a03 : C4.Adj 0 3 := by decide
    intro i
    fin_cases i
    · exact SimpleGraph.Reachable.refl _
    · exact a01.reachable
    · exact a01.reachable.trans a12.reachable
    · exact a03.reachable
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

theorem lower (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : CircleFlag G) : 4 ≤ Fintype.card V ∧ 4 ≤ G.edgeFinset.card := by
  classical
  obtain ⟨hc, hd, ht⟩ := h
  have hV : 4 ≤ Fintype.card V := by
    obtain ⟨v⟩ := hc.nonempty
    have h2 : (G.neighborFinset v).card = 2 := hd v
    obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp h2
    have hx : G.Adj v x := by
      have : x ∈ G.neighborFinset v := by rw [hs]; simp
      simpa using this
    have hy : G.Adj v y := by
      have : y ∈ G.neighborFinset v := by rw [hs]; simp
      simpa using this
    have hnxy : ¬ G.Adj x y := fun hh => ht v x y hx hh hy.symm
    have h2x : (G.neighborFinset x).card = 2 := hd x
    obtain ⟨p, q, hpq, hsx⟩ := Finset.card_eq_two.mp h2x
    have hmem : ∀ z, G.Adj x z ↔ z = p ∨ z = q := by
      intro z
      have : z ∈ G.neighborFinset x ↔ z ∈ ({p, q} : Finset V) := by rw [hsx]
      simpa using this
    have hvx : v ≠ x := G.ne_of_adj hx
    have hvy : v ≠ y := G.ne_of_adj hy
    obtain ⟨z, hz, hzv⟩ : ∃ z, G.Adj x z ∧ z ≠ v := by
      by_cases hp : p = v
      · refine ⟨q, (hmem q).mpr (Or.inr rfl), ?_⟩
        intro hq; exact hpq (hp.trans hq.symm)
      · exact ⟨p, (hmem p).mpr (Or.inl rfl), hp⟩
    have hzx : z ≠ x := (G.ne_of_adj hz).symm
    have hzy : z ≠ y := fun e => hnxy (e ▸ hz)
    have hcard : ({v, x, y, z} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hzy.symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hxy, hzx.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hvx, hvy, hzv.symm⟩
    rw [← hcard]
    exact Finset.card_le_univ _
  refine ⟨hV, ?_⟩
  have hsum := G.sum_degrees_eq_twice_card_edges
  have : ∑ v : V, G.degree v = 2 * Fintype.card V := by
    simp [hd, mul_comm]
  omega

end Pre0Mo362427

theorem OMA.solution : type_of% @OMA.S_mo_362427.main := by
  refine ⟨⟨Pre0Mo362427.C4, inferInstance, ⟨Pre0Mo362427.c4conn, by decide, by decide⟩, by decide⟩, ?_⟩
  intro V _ G _ h
  exact Pre0Mo362427.lower V G h
