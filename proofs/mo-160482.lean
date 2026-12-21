import OMAStatements.S_mo_160482

namespace OMA.P_mo_160482
open OMA.S_mo_160482

def actF (p : F) : Frame → F
  | .n => F.neg p
  | .b => F.box p
  | .u x => F.univ x p
  | .left q => F.arr p q
  | .right q => F.arr q p

def runF : List Frame → F → F
  | [], p => p
  | f :: fs, p => runF fs (actF p f)

def setoid (s4 : Bool) : Setoid F where
  r p q := ∀ c, Der s4 (runF c p) ↔ Der s4 (runF c q)
  iseqv := ⟨fun _ _ => Iff.rfl, fun h c => (h c).symm, fun h1 h2 c => (h1 c).trans (h2 c)⟩

lemma act_r {s4 : Bool} {p q : F} (h : (setoid s4).r p q) (f : Frame) :
    (setoid s4).r (actF p f) (actF q f) := fun c => h (f :: c)

def term (s4 : Bool) : MatrixModel where
  A := Quotient (setoid s4)
  pred k l := Quotient.mk _ (F.atom k l)
  N := Quotient.lift (fun p => Quotient.mk _ (F.neg p)) (fun _ _ h => Quotient.sound (act_r h .n))
  I := Quotient.lift₂ (fun p q => Quotient.mk _ (F.arr p q)) (fun a₁ b₁ a₂ b₂ h1 h2 =>
    Quotient.sound ((setoid s4).iseqv.trans (act_r h1 (.left b₁)) (act_r h2 (.right a₂))))
  B := Quotient.lift (fun p => Quotient.mk _ (F.box p)) (fun _ _ h => Quotient.sound (act_r h .b))
  U x := Quotient.lift (fun p => Quotient.mk _ (F.univ x p)) (fun _ _ h => Quotient.sound (act_r h (.u x)))
  D := Quotient.lift (Der s4) (fun _ _ h => propext (h []))

lemma val_term (s4 : Bool) (p : F) : val (term s4) p = Quotient.mk _ p := by
  induction p with
  | atom k l => rfl
  | neg p ih => simp only [val, ih]; rfl
  | arr p q ih1 ih2 => simp only [val, ih1, ih2]; rfl
  | box p ih => simp only [val, ih]; rfl
  | univ x p ih => simp only [val, ih]; rfl

lemma act_term (s4 : Bool) (p : F) (f : Frame) :
    act (term s4) (Quotient.mk _ p) f = Quotient.mk _ (actF p f) := by
  cases f with
  | n => rfl
  | b => rfl
  | u x => rfl
  | left q => simp only [act, val_term]; rfl
  | right q => simp only [act, val_term]; rfl

lemma run_term (s4 : Bool) (c : List Frame) (p : F) :
    run (term s4) c (Quotient.mk _ p) = Quotient.mk _ (runF c p) := by
  induction c generalizing p with
  | nil => rfl
  | cons f fs ih => simp only [run, runF, act_term, ih]; rfl

lemma term_reduced (s4 : Bool) : reduced (term s4) := by
  intro a b h
  induction a using Quotient.inductionOn with
  | h p =>
  induction b using Quotient.inductionOn with
  | h q =>
  apply Quotient.sound
  intro c
  have := h c
  rwa [run_term, run_term] at this

lemma term_adm (s4 : Bool) : admissible s4 (term s4) := by
  refine ⟨fun p hp => ?_, fun a b => ?_, fun a => ?_, fun x a => ?_⟩
  · rw [val_term]; exact Der.ax hp
  · induction a using Quotient.inductionOn with
    | h p =>
    induction b using Quotient.inductionOn with
    | h q => exact fun h1 h2 => Der.mp h1 h2
  · induction a using Quotient.inductionOn with
    | h p => exact fun h1 => Der.nec h1
  · induction a using Quotient.inductionOn with
    | h p => exact fun h1 => Der.gen x h1

end OMA.P_mo_160482

open OMA.S_mo_160482 OMA.P_mo_160482 in
/-- Soundness by induction on derivations; completeness via the Lindenbaum term model quotiented by the Leibniz congruence of derivability, which is admissible and reduced. -/
theorem OMA.solution : type_of% @OMA.S_mo_160482.main := by
  intro s4 p
  constructor
  · intro hp M hM _
    induction hp with
    | ax h => exact hM.1 _ h
    | mp _ _ ih1 ih2 => exact hM.2.1 _ _ ih1 ih2
    | nec _ ih => exact hM.2.2.1 _ ih
    | gen x _ ih => exact hM.2.2.2 x _ ih
  · intro h
    have := h (term s4) (term_adm s4) (term_reduced s4)
    rw [val_term] at this
    exact this
