import OMAStatements.S_mo_375806
import Mathlib

namespace OMA.P_mo_375806
open OMA.S_mo_375806

theorem perm_ext {A : Type} (p q : Perm A) (h : p.f = q.f) : p = q := by
  have hinv : p.inv = q.inv := by
    funext y
    calc p.inv y = p.inv (q.f (q.inv y)) := by rw [q.right]
      _ = p.inv (p.f (q.inv y)) := by rw [h]
      _ = q.inv y := p.left _
  cases p; cases q
  cases h; cases hinv; rfl

def invPerm {A : Type} (g : Perm A) : Perm A := ⟨g.inv, g.f, g.right, g.left⟩

def lift {A : Type} (g : Perm A) : Perm (Perm A) where
  f p := compose g p
  inv p := compose (invPerm g) p
  left _ := perm_ext _ _ (funext fun _ => g.left _)
  right _ := perm_ext _ _ (funext fun _ => g.right _)

def liftDescent {C : Atlas} {A : Type} (F : Descent C A) : Descent C (Perm A) where
  step r := lift (F.step r)
  locally r := C.enlarge r _ _ (F.locally r) (fun s hs => by simp only [hs])
  unit u := perm_ext _ _ (funext fun p => perm_ext _ _ (by
    show (compose (F.step (C.diag u)) p).f = p.f
    rw [F.unit]; rfl))
  cocycle r s h := perm_ext _ _ (funext fun p => perm_ext _ _ (by
    show (compose (F.step (C.join r s h)) p).f = _
    rw [F.cocycle]; rfl))

end OMA.P_mo_375806

/-- Use the frame torsor: U acts on frames by left composition with F, sheet = identity, label p = p.f, unlabel p = p.inv. -/
theorem OMA.solution : type_of% @OMA.S_mo_375806.main := by
  intro C n F
  refine ⟨OMA.P_mo_375806.perm_ext, OMA.P_mo_375806.liftDescent F, OMA.S_mo_375806.ident,
    fun p => p.f, fun p => p.inv, fun i => rfl, fun p i => ⟨p.left i, p.right i⟩,
    fun r p i => rfl, fun r p x => ?_, fun r p q => ⟨?_, ?_⟩⟩
  · show p.inv ((F.step r).inv ((F.step r).f x)) = p.inv x
    rw [(F.step r).left]
  · rintro rfl i; rfl
  · intro h
    exact OMA.P_mo_375806.perm_ext _ _ (funext fun i => (h i).symm)
