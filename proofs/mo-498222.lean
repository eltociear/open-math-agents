import OMAStatements.S_mo_498222
import Mathlib

namespace OMA.P_mo_498222
open OMA.S_mo_498222

open Classical in
/-- Recursive refinement of a chain inside the cone below `p0`. -/
noncomputable def refine (P : ForcingPoset) (G : P.Carrier → Prop) (p0 : P.Carrier) (W : OMA.S_mo_498222.WellOrder)
    (f : W.Idx → P.Carrier) : W.Idx → P.Carrier :=
  W.wf.fix (fun i gprev =>
    if h : ∃ r, G r ∧ P.le r (f i) ∧ P.le r p0 ∧ ∀ j (hj : W.lt j i), P.le r (gprev j hj)
    then Classical.choose h else p0)

open Classical in
lemma refine_spec (P : ForcingPoset) (G : P.Carrier → Prop) (p0 : P.Carrier) (W : OMA.S_mo_498222.WellOrder)
    (f : W.Idx → P.Carrier) (hp0 : G p0) (hU : ∀ q, P.le q p0 → G q)
    (hdir : ∀ p q : P.Carrier, G p → G q → ∃ r : P.Carrier, G r ∧ P.le r p ∧ P.le r q)
    (hf : ∀ i, G (f i)) (hcl : ∀ i : W.Idx, IsClosedFor P (fun _ => True) (initSeg W i)) :
    ∀ i, G (refine P G p0 W f i) ∧ P.le (refine P G p0 W f i) (f i) ∧
      P.le (refine P G p0 W f i) p0 ∧
      ∀ j, W.lt j i → P.le (refine P G p0 W f i) (refine P G p0 W f j) := by
  intro i
  induction i using W.wf.induction with
  | h i IH =>
    have heq : refine P G p0 W f i =
        (if h : ∃ r, G r ∧ P.le r (f i) ∧ P.le r p0 ∧
            ∀ j (hj : W.lt j i), P.le r (refine P G p0 W f j)
          then Classical.choose h else p0) := by
      unfold refine
      rw [WellFounded.fix_eq]
    have hex : ∃ r, G r ∧ P.le r (f i) ∧ P.le r p0 ∧
        ∀ j (hj : W.lt j i), P.le r (refine P G p0 W f j) := by
      by_cases hne : ∃ j, W.lt j i
      · obtain ⟨j0, hj0⟩ := hne
        obtain ⟨b, -, hb⟩ := hcl i (fun j => refine P G p0 W f j.1)
          ⟨fun _ => trivial, fun a c hac => (IH c.1 c.2).2.2.2 a.1 hac⟩
        have hbp : P.le b p0 := P.le_trans (hb ⟨j0, hj0⟩) (IH j0 hj0).2.2.1
        obtain ⟨r, hr, hrb, hrf⟩ := hdir b (f i) (hU b hbp) (hf i)
        exact ⟨r, hr, hrf, P.le_trans hrb hbp, fun j hj => P.le_trans hrb (hb ⟨j, hj⟩)⟩
      · obtain ⟨r, hr, hrp, hrf⟩ := hdir p0 (f i) hp0 (hf i)
        exact ⟨r, hr, hrf, hrp, fun j hj => absurd ⟨j, hj⟩ hne⟩
    rw [heq, dif_pos hex]
    have := Classical.choose_spec hex
    exact ⟨this.1, this.2.1, this.2.2.1, fun j hj => this.2.2.2 j hj⟩

lemma lower (P : ForcingPoset) (G : P.Carrier → Prop) (p0 : P.Carrier) (W : OMA.S_mo_498222.WellOrder)
    (hp0 : G p0) (hU : ∀ q, P.le q p0 → G q)
    (hdir : ∀ p q : P.Carrier, G p → G q → ∃ r : P.Carrier, G r ∧ P.le r p ∧ P.le r q)
    (hH : IsHereditarilyClosed P W) (f : W.Idx → P.Carrier) (hf : ∀ i, G (f i)) :
    ∃ b, P.le b p0 ∧ ∀ i, P.le b (f i) := by
  have hs := refine_spec P G p0 W f hp0 hU hdir hf hH.2
  by_cases hW : Nonempty W.Idx
  · obtain ⟨i0⟩ := hW
    obtain ⟨b, -, hb⟩ := hH.1 (refine P G p0 W f) ⟨fun _ => trivial, fun a c hac => (hs c).2.2.2 a hac⟩
    exact ⟨b, P.le_trans (hb i0) (hs i0).2.2.1, fun i => P.le_trans (hb i) (hs i).2.1⟩
  · exact ⟨p0, P.le_refl p0, fun i => absurd ⟨i⟩ hW⟩

end OMA.P_mo_498222

open OMA.S_mo_498222 OMA.P_mo_498222 in
/-- Genericity against the (G-dependent) dense set of non-members gives a cone below `p0` inside `G`;
density uses the dense set of conditions incompatible with `π r` or below some `π d`; closure is by a
recursive refinement of the chain inside that cone, then restricting the `R`-chain to the lower bound. -/
theorem OMA.solution : type_of% @OMA.S_mo_498222.main := by
  intro iter D G W hD hG
  obtain ⟨⟨⟨g0, hg0⟩, hup, hdir⟩, hgen⟩ := hG
  have hcone : ∃ p0, G p0 ∧ ∀ q, iter.P.le q p0 → G q := by
    by_contra hne
    push Not at hne
    obtain ⟨p, hp, hnp⟩ := hgen (fun d => ¬ G d) (fun p => by
      by_cases hp : G p
      · obtain ⟨q, hq, hnq⟩ := hne p hp
        exact ⟨q, hnq, hq⟩
      · exact ⟨p, hp, iter.P.le_refl p⟩)
    exact hnp hp
  obtain ⟨p0, hp0, hU⟩ := hcone
  have part1 : IsDense (quotientPoset iter G) (sliceSet iter G D) := by
    rintro ⟨r, hr⟩
    obtain ⟨p, hpG, hpE⟩ := hgen (fun p => (∃ d, D d ∧ iter.R.le d r ∧ iter.P.le p (iter.π d)) ∨
        ∀ s, ¬ (iter.P.le s p ∧ iter.P.le s (iter.π r))) (fun p => by
      by_cases hc : ∃ s, iter.P.le s p ∧ iter.P.le s (iter.π r)
      · obtain ⟨s, hsp, hsr⟩ := hc
        obtain ⟨d, hdD, hdle⟩ := hD (iter.restrict s r hsr)
        have hπ : iter.P.le (iter.π d) s := by
          have := iter.π_mono hdle
          rwa [iter.π_restrict] at this
        exact ⟨iter.π d, Or.inl ⟨d, hdD, iter.R.le_trans hdle (iter.restrict_le s r hsr),
          iter.P.le_refl _⟩, iter.P.le_trans hπ hsp⟩
      · push Not at hc
        exact ⟨p, Or.inr (fun s hs => by have := hc s hs.1; exact this hs.2), iter.P.le_refl p⟩)
    rcases hpE with ⟨d, hdD, hdr, hpd⟩ | hinc
    · exact ⟨⟨d, hup p _ hpG hpd⟩, hdD, hdr⟩
    · obtain ⟨s, -, hs1, hs2⟩ := hdir p (iter.π r) hpG hr
      exact absurd ⟨hs1, hs2⟩ (hinc s)
  refine ⟨part1, fun hH f hf => ?_, fun hH hDc hPO f hf => ?_⟩
  · obtain ⟨b, hbp, hb⟩ := lower iter.P G p0 W hp0 hU hdir hH f hf.1
    exact ⟨b, hU b hbp, hb⟩
  · obtain ⟨hfS, hfd⟩ := hf
    obtain ⟨q, hqp, hq⟩ := lower iter.P G p0 W hp0 hU hdir hH (fun i => iter.π (f i).1)
      (fun i => (f i).2)
    obtain ⟨c, hcD, hc⟩ := hDc (fun i => iter.restrict q (f i).1 (hq i))
      ⟨fun i => hPO _ _ _ (hfS i),
       fun i j hij => iter.restrict_mono (hq j) (hq i) (iter.P.le_refl q) (hfd i j hij)⟩
    by_cases hW : Nonempty W.Idx
    · obtain ⟨i0⟩ := hW
      have hπc : iter.P.le (iter.π c) q := by
        have := iter.π_mono (hc i0)
        rwa [iter.π_restrict] at this
      exact ⟨⟨c, hU _ (iter.P.le_trans hπc hqp)⟩, hcD,
        fun i => iter.R.le_trans (hc i) (iter.restrict_le _ _ _)⟩
    · obtain ⟨r, hr⟩ := iter.π_surj_below p0
      obtain ⟨d, hd, -⟩ := part1 ⟨r, hU _ hr⟩
      exact ⟨d, hd, fun i => absurd ⟨i⟩ hW⟩
