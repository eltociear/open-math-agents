import OMAStatements.S_mo_355717
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

namespace OMA.P_mo_355717
open OMA.S_mo_355717

def toG (z : GaussInt) : GaussianInt := ⟨z.re, z.im⟩

theorem toG_inj {z w : GaussInt} (h : toG z = toG w) : z = w := by
  cases z; cases w
  simp only [toG, Zsqrtd.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1; subst h2; rfl

theorem toG_add (z w : GaussInt) : toG (GaussInt.add z w) = toG z + toG w := by
  ext <;> simp [toG, GaussInt.add]

theorem toG_mul (z w : GaussInt) : toG (GaussInt.mul z w) = toG z * toG w := by
  ext <;> simp [toG, GaussInt.mul] <;> ring

theorem toG_zero : toG GaussInt.zero = 0 := by ext <;> rfl

theorem foldl_eq (f : List Bool → GaussInt) (l : List (List Bool)) (init : GaussInt) :
    toG (l.foldl (fun acc v => GaussInt.add acc (f v)) init) =
      toG init + (l.map (fun v => toG (f v))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, toG_add]; ring

theorem gaussSum_eq (n : Nat) (q : List Bool → Nat) :
    toG (S_mo_355717.gaussSum n q) = ((allBits n).map (fun v => toG (GaussInt.powI (q v)))).sum := by
  unfold S_mo_355717.gaussSum
  rw [foldl_eq, toG_zero, zero_add]

theorem powI_mod (k : Nat) : GaussInt.powI (k % 4) = GaussInt.powI k := by
  unfold GaussInt.powI; rw [Nat.mod_mod]

theorem powI_add (a b : Nat) :
    toG (GaussInt.powI (a + b)) = toG (GaussInt.powI a) * toG (GaussInt.powI b) := by
  rw [← powI_mod (a + b), ← powI_mod a, ← powI_mod b, Nat.add_mod]
  have ha : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hb : b % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize a % 4 = x at ha ⊢
  generalize b % 4 = y at hb ⊢
  interval_cases x <;> interval_cases y <;> decide

theorem allBits_length : ∀ (n : Nat) (v : List Bool), v ∈ allBits n → v.length = n
  | 0, v, h => by simp [allBits] at h; subst h; rfl
  | n + 1, v, h => by
    simp only [allBits, List.mem_append, List.mem_map] at h
    rcases h with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> simp [allBits_length n w hw]

theorem allBits_add (n1 n2 : Nat) :
    allBits (n1 + n2) = (allBits n1).flatMap (fun a => (allBits n2).map (a ++ ·)) := by
  induction n1 with
  | zero => simp [allBits]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [allBits, ih, List.flatMap_append, List.map_flatMap, List.flatMap_map,
      List.map_map]
    rfl

theorem sum_flat (A B : List (List Bool)) (F : List Bool → GaussianInt)
    (f g : List Bool → GaussianInt) (hF : ∀ a ∈ A, ∀ b ∈ B, F (a ++ b) = f a * g b) :
    ((A.flatMap (fun a => B.map (a ++ ·))).map F).sum = (A.map f).sum * (B.map g).sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [ih (fun a' ha' b hb => hF a' (List.mem_cons_of_mem _ ha') b hb), add_mul, List.map_map]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro b hb
    exact hF a (List.mem_cons_self) b hb

theorem gauss_mul (n1 n2 : Nat) (q1 q2 : List Bool → Nat) :
    S_mo_355717.gaussSum (n1 + n2) (sumQuad n1 q1 q2) =
      GaussInt.mul (S_mo_355717.gaussSum n1 q1) (S_mo_355717.gaussSum n2 q2) := by
  apply toG_inj
  rw [toG_mul, gaussSum_eq, gaussSum_eq, gaussSum_eq, allBits_add]
  apply sum_flat
  intro a ha b hb
  have hla := allBits_length n1 a ha
  simp only [sumQuad, powI_mod]
  rw [powI_add]
  congr 3
  · rw [← hla, List.take_left]
  · rw [← hla, List.drop_left]

theorem xor_self_bits : ∀ x : List Bool, xorBits x x = zeroBits x.length
  | [] => rfl
  | a :: x => by
    simp only [xorBits, zeroBits, List.zipWith_cons_cons, Bool.xor_self, List.length_cons,
      List.replicate_succ, List.cons.injEq, true_and]
    exact xor_self_bits x

theorem len1 (x : List Bool) (h : x.length = 1) : ∃ a, x = [a] := by
  rcases x with _ | ⟨a, _ | ⟨b, x⟩⟩ <;> simp at h ⊢

theorem len2 (x : List Bool) (h : x.length = 2) : ∃ a b, x = [a, b] := by
  rcases x with _ | ⟨a, _ | ⟨b, _ | ⟨c, x⟩⟩⟩ <;> simp at h ⊢

theorem gauss_iter (k : Nat) : S_mo_355717.gaussSum k (qRP2Sum k) = GaussInt.pow ⟨1, 1⟩ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := gauss_mul 1 k qRP2Pos (qRP2Sum k)
    rw [Nat.add_comm 1 k] at h
    simp only [qRP2Sum, GaussInt.pow]
    rw [h, ih]
    rfl

end OMA.P_mo_355717

open OMA.S_mo_355717 OMA.P_mo_355717 in
/-- Additive-torsion arguments, the diagonal identity from q(x+x)=q(0), multiplicativity of the Gauss sum via a lexicographic split of the bit-vector list mapped into Mathlib's Gaussian integers, and explicit finite checks. -/
theorem OMA.solution : type_of% @OMA.S_mo_355717.main := by
  refine ⟨?_, ?_, ?_, gauss_mul, ?_, ?_, ?_⟩
  · intro G A _ _ ω h2 hadd x
    rw [← hadd, h2]
    have := hadd 0 0
    simp only [add_zero] at this
    have h0 : ω 0 = 0 := by
      have := congrArg (fun t => t - ω 0) this
      simpa using this.symm
    exact h0
  · intro G _ ω h2 hadd x
    have h0 : ω 0 = 0 := by
      have := hadd 0 0
      simp only [add_zero] at this
      omega
    have := hadd x x
    rw [h2, h0] at this
    omega
  · intro n B q ⟨hz, hq⟩ x hx
    have := hq x x hx hx
    rw [xor_self_bits, hx] at this
    split_ifs at this ⊢ <;> omega
  · refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, rfl, rfl⟩
    · intro x y hx hy
      obtain ⟨a, rfl⟩ := len1 x hx
      obtain ⟨b, rfl⟩ := len1 y hy
      cases a <;> cases b <;> decide
    · intro x y hx hy
      obtain ⟨a, rfl⟩ := len1 x hx
      obtain ⟨b, rfl⟩ := len1 y hy
      cases a <;> cases b <;> decide
  · refine ⟨gauss_iter, ?_, ?_, ?_, ?_, ?_⟩
    · rw [gauss_iter]; rfl
    · rw [gauss_iter]; rfl
    · rw [gauss_iter]; rfl
    · rw [gauss_iter]; unfold GaussInt.isPosReal; decide
    · intro k h1 h7
      rw [gauss_iter]
      unfold GaussInt.isPosReal
      interval_cases k <;> decide
  · refine ⟨rfl, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, rfl, rfl⟩
    · intro x y hx hy
      obtain ⟨a, b, rfl⟩ := len2 x hx
      obtain ⟨c, d, rfl⟩ := len2 y hy
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    · intro x y hx hy
      obtain ⟨a, b, rfl⟩ := len2 x hx
      obtain ⟨c, d, rfl⟩ := len2 y hy
      cases a <;> cases b <;> cases c <;> cases d <;> decide
