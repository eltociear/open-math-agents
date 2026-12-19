import OMAStatements.S_mo_234144
import Mathlib

namespace OMA.P_mo_234144
open OMA.S_mo_234144

def limObj (T : Tower) : OMA.S_mo_234144.SSet where
  obj n := {x : ∀ r, (T.stage r).obj n // ∀ r, (T.down r).fn n (x (r + 1)) = x r}
  res f x := ⟨fun r => (T.stage r).res f (x.1 r), fun r => by
    rw [(T.down r).nat, x.2 r]⟩
  rid n x := Subtype.ext (funext fun r => (T.stage r).rid n (x.1 r))
  comp g f x := Subtype.ext (funext fun r => (T.stage r).comp g f (x.1 r))

def limπ (T : Tower) (r : Nat) : SMap (limObj T) (T.stage r) :=
  ⟨fun _ x => x.1 r, fun _ _ => rfl⟩

theorem limCone (T : Tower) : LimitCone T (limObj T) (limπ T) :=
  ⟨fun _ x r => x.2 r, fun _ x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩,
    fun _ _ _ h => Subtype.ext (funext h)⟩

def hornAt {T : Tower} {L : OMA.S_mo_234144.SSet} (π : ∀ r, SMap L (T.stage r)) {n : Nat} {k : Fin (n + 1)}
    (a : Horn L n k) (r : Nat) : Horn (T.stage r) n k :=
  ⟨fun f h => (π r).fn _ (a.face f h), fun f g h hg => by rw [a.nat f g h hg, (π r).nat]⟩

noncomputable def seqLift {T : Tower} {L : OMA.S_mo_234144.SSet} (π : ∀ r, SMap L (T.stage r))
    (hc : ∀ n (x : L.obj n) r, (T.down r).fn n ((π (r + 1)).fn n x) = (π r).fn n x)
    {n : Nat} (hn : 0 < n) {k : Fin (n + 1)} (a : Horn L n k)
    (h0 : Kan (T.stage 0)) (hF : ∀ r, KanFibration (T.down r)) :
    ∀ r, {x : (T.stage r).obj n // Fills (hornAt π a r) x}
  | 0 => ⟨Classical.choose (h0 n hn k (hornAt π a 0)),
      Classical.choose_spec (h0 n hn k (hornAt π a 0))⟩
  | r + 1 =>
    let prev := seqLift π hc hn a h0 hF r
    have ex := hF r n hn k (hornAt π a (r + 1)) prev.1 (fun m f h => by
      rw [prev.2 m f h]; exact (hc m _ r).symm)
    ⟨Classical.choose ex, (Classical.choose_spec ex).1⟩

theorem seqLift_succ {T : Tower} {L : OMA.S_mo_234144.SSet} (π : ∀ r, SMap L (T.stage r))
    (hc : ∀ n (x : L.obj n) r, (T.down r).fn n ((π (r + 1)).fn n x) = (π r).fn n x)
    {n : Nat} (hn : 0 < n) {k : Fin (n + 1)} (a : Horn L n k)
    (h0 : Kan (T.stage 0)) (hF : ∀ r, KanFibration (T.down r)) (r : Nat) :
    (T.down r).fn n (seqLift π hc hn a h0 hF (r + 1)).1 = (seqLift π hc hn a h0 hF r).1 :=
  (Classical.choose_spec (hF r n hn k (hornAt π a (r + 1)) (seqLift π hc hn a h0 hF r).1
    (fun m f h => by rw [(seqLift π hc hn a h0 hF r).2 m f h]; exact (hc m _ r).symm))).2

end OMA.P_mo_234144

/-- The limit is the presheaf of compatible sequences; a horn in it is filled by lifting stage by
stage (Kan at stage 0, relative lifts along each fibration) and gluing via the limit property. -/
theorem OMA.solution : type_of% @OMA.S_mo_234144.main := by
  open OMA.S_mo_234144 OMA.P_mo_234144 in
  intro T
  refine ⟨⟨limObj T, limπ T, limCone T⟩, fun h0 hF L π hL n hn k a => ?_⟩
  obtain ⟨y, hy⟩ := hL.2.1 n (fun r => (seqLift π hL.1 hn a h0 hF r).1)
    (seqLift_succ π hL.1 hn a h0 hF)
  refine ⟨y, fun m f h => hL.2.2 m _ _ fun r => ?_⟩
  rw [(π r).nat, hy r]
  exact (seqLift π hL.1 hn a h0 hF r).2 m f h
