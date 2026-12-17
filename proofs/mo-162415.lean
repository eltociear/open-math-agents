import OMAStatements.S_mo_162415
import Mathlib.Tactic

namespace OMA.P_mo_162415
open OMA.S_mo_162415

def Zmon : OMA.S_mo_162415.CommMonoid where
  M := Int
  one := 1
  mul := fun a b => a * b
  mul_assoc := fun a b c => Int.mul_assoc a b c
  mul_comm := fun a b => Int.mul_comm a b
  one_mul := fun a => Int.one_mul a

def Rw : RingSpectrumData where
  OmegaInf := Zmon
  Pi0 := Zmon
  pi0Map := fun x => x
  pi0Map_one := rfl
  pi0Map_mul := fun _ _ => rfl
  NegPi := fun _ => Bool

theorem part1 (R : RingSpectrumData) :
      IsUnit R.Pi0 (R.pi0Map R.OmegaInf.one) ∧
      (∀ x y : GL1 R, IsUnit R.Pi0 (R.pi0Map (R.OmegaInf.mul x.1 y.1))) ∧
      (∃ proj : GL1 R → Units R.Pi0, ∀ x : GL1 R, (proj x).1 = R.pi0Map x.1) ∧
      (∃ f : GL1 R → GL1 (connectiveCover R), IsBijection f) := by
  refine ⟨⟨R.Pi0.one, by rw [R.pi0Map_one, R.Pi0.one_mul]⟩, ?_,
    ⟨fun x => ⟨R.pi0Map x.1, x.2⟩, fun _ => rfl⟩,
    ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩⟩
  rintro ⟨x, a, ha⟩ ⟨y, b, hb⟩
  refine ⟨R.Pi0.mul a b, ?_⟩
  rw [R.pi0Map_mul, R.Pi0.mul_assoc, R.Pi0.mul_comm a b, ← R.Pi0.mul_assoc _ b a, hb,
    R.Pi0.one_mul, ha]

theorem part2 (Adj : AdjunctionData) (R : Adj.CAlgObj) (k : Int) (hk : k < 0) :
    IsTrivialHom (Adj.SpHom (Adj.sphere k) (Adj.U R)) := by
  have hF := Adj.F_neg_initial k hk
  have key : ∀ a b : Adj.CAlgHom (Adj.F (Adj.sphere k)) R, a = b := by
    rw [hF]; exact (Adj.S0_initial R).2
  obtain ⟨h, _⟩ := (Adj.S0_initial R).1
  refine ⟨⟨Adj.adjFwd _ _ (hF ▸ h), trivial⟩, fun x y => ?_⟩
  rw [← Adj.adj_right _ _ x, ← Adj.adj_right _ _ y]
  exact congrArg _ (key _ _)

end OMA.P_mo_162415

/-- Units are closed under products by commutativity, the connective cover leaves `GL1`
unchanged definitionally, the adjunction transports uniqueness of maps out of the initial
object, and the integers give the witness. -/
theorem OMA.solution : type_of% @OMA.S_mo_162415.main := by
  open OMA.S_mo_162415 OMA.P_mo_162415 in
  refine ⟨part1, part2, Rw, ⟨true, false, fun h => Bool.noConfusion (show (true : Bool) = false from h)⟩, ?_, ⟨(0 : Int), ?_⟩⟩
  · refine ⟨⟨(1 : Int), (1 : Int), rfl⟩, ⟨(-1 : Int), (-1 : Int), rfl⟩, ?_⟩
    intro h
    have : (1 : Int) = -1 := congrArg Subtype.val h
    omega
  · show ¬ ∃ y : Int, (0 : Int) * y = 1
    simp
