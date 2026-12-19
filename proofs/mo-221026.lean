import OMAStatements.S_mo_221026
import Mathlib

namespace OMA.P_mo_221026
open OMA.S_mo_221026

def build (p a : Nat → Nat) (base : List Nat) : Nat → List Nat
  | 0 => base
  | j+1 => copies (p j - 1) (a j) (build p a base j)

def S (p a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => S p a j + (p j - 1) * a j

theorem copies_sum (d m : Nat) (l : List Nat) : (copies d m l).sum = d * m + l.sum := by
  induction m with
  | zero => simp [copies]
  | succ m ih => simp [copies, ih]; ring

theorem copies_pos (d m : Nat) (l : List Nat) (hd : 0 < d) (hl : ∀ x ∈ l, 0 < x) :
    ∀ x ∈ copies d m l, 0 < x := by
  induction m with
  | zero => simpa [copies] using hl
  | succ m ih =>
    intro x hx
    simp only [copies, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hd
    · exact ih x hx

theorem build_sum (p a : Nat → Nat) (base : List Nat) (j : Nat) :
    (build p a base j).sum = S p a j + base.sum := by
  induction j with
  | zero => simp [build, S]
  | succ j ih => simp [build, S, copies_sum, ih]; ring

theorem build_pos (p a : Nat → Nat) (hp : ∀ i, 2 < p i) (base : List Nat)
    (hb : ∀ x ∈ base, 0 < x) (j : Nat) : ∀ x ∈ build p a base j, 0 < x := by
  induction j with
  | zero => simpa [build] using hb
  | succ j ih => exact copies_pos _ _ _ (by have := hp j; omega) ih

theorem S_le (p a : Nat → Nat) (q : Nat) (j : Nat) (ha : ∀ i, i < j → a i ≤ q) :
    S p a j ≤ q * budget p j := by
  induction j with
  | zero => simp [S]
  | succ j ih =>
    simp only [S, budget]
    have h1 := ih (fun i hi => ha i (by omega))
    have h2 : (p j - 1) * a j ≤ (p j - 1) * q := Nat.mul_le_mul_left _ (ha j (by omega))
    nlinarith

section
variable {T : Type} (cls : List Nat → T) (betti : T → Nat)

theorem betti_copies (hb : ∀ d l, 0 < d → betti (cls (d :: l)) = (d+1) * betti (cls l))
    (d m : Nat) (l : List Nat) (hd : 0 < d) :
    betti (cls (copies d m l)) = (d+1)^m * betti (cls l) := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [copies, hb _ _ hd, ih]; ring

end

theorem v_two (v : Nat → Nat → Nat) (h2 : ∀ i n, 0 < n → v i (2*n) = v i n) (i r N : Nat)
    (hN : 0 < N) : v i (2^r * N) = v i N := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_comm (2^r) 2, mul_assoc, h2 _ _ (by positivity), ih]

theorem v_p (p : Nat → Nat) (v : Nat → Nat → Nat)
    (hv : ∀ i j n, 0 < n → v i (p j * n) = v i n + if i = j then 1 else 0)
    (hp : ∀ i, 2 < p i) (i j m N : Nat) (hN : 0 < N) :
    v i (p j ^ m * N) = v i N + if i = j then m else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < p j ^ m * N := by have := hp j; positivity
    rw [pow_succ, mul_comm (p j ^ m) (p j), mul_assoc, hv _ _ _ hpos, ih]
    split_ifs <;> ring

end OMA.P_mo_221026

/-- Use `a_j ≤ n/C` copies of `ℙ^{p_j-1}` for `j < k` (with `C = budget + 1`), padded by copies of
`ℙ¹`; the total Betti number is `∏ p_jᵃʲ · 2^r`, and the valuations `v i` recover each `a_i`. -/
theorem OMA.solution : type_of% @OMA.S_mo_221026.main := by
  intro T cls betti p v h0 hb hp hv1 hv2 hvp k
  refine ⟨OMA.S_mo_221026.budget p k + 1, by omega, fun n => ?_⟩
  set C := OMA.S_mo_221026.budget p k + 1 with hC
  let A : (Fin k → Fin (n / C + 1)) → Nat → Nat := fun x j => if h : j < k then (x ⟨j, h⟩ : Nat) else 0
  have hA : ∀ x i, i < k → A x i ≤ n / C := by
    intro x i hi
    simp only [A, dif_pos hi]
    exact Nat.lt_succ_iff.mp (x ⟨i, hi⟩).isLt
  have hSle : ∀ x, OMA.P_mo_221026.S p (A x) k ≤ n := by
    intro x
    have h1 := OMA.P_mo_221026.S_le p (A x) (n / C) k (hA x)
    have h2 : n / C * OMA.S_mo_221026.budget p k ≤ n / C * C := Nat.mul_le_mul_left _ (by omega)
    have h3 : n / C * C ≤ n := Nat.div_mul_le_self n C
    omega
  let F : (Fin k → Fin (n / C + 1)) → List Nat := fun x =>
    OMA.P_mo_221026.build p (A x)
      (OMA.S_mo_221026.copies 1 (n - OMA.P_mo_221026.S p (A x) k) []) k
  have hbase : ∀ r, ∀ x ∈ OMA.S_mo_221026.copies 1 r [], 0 < x :=
    fun r => OMA.P_mo_221026.copies_pos 1 r [] (by omega) (by simp)
  -- Betti number of a build
  have hbetti : ∀ (a : Nat → Nat) (r j : Nat),
      0 < betti (cls (OMA.P_mo_221026.build p a (OMA.S_mo_221026.copies 1 r []) j)) ∧
      ∀ i, v i (betti (cls (OMA.P_mo_221026.build p a (OMA.S_mo_221026.copies 1 r []) j)))
        = if i < j then a i else 0 := by
    intro a r j
    induction j with
    | zero =>
      simp only [OMA.P_mo_221026.build]
      rw [OMA.P_mo_221026.betti_copies cls betti hb 1 r [] (by omega), h0]
      refine ⟨by positivity, fun i => ?_⟩
      rw [OMA.P_mo_221026.v_two v hv2 i r 1 (by omega), hv1]; simp
    | succ j ih =>
      simp only [OMA.P_mo_221026.build]
      have hpj : p j - 1 + 1 = p j := by have := hp j; omega
      rw [OMA.P_mo_221026.betti_copies cls betti hb _ _ _ (by have := hp j; omega), hpj]
      refine ⟨by have := hp j; have := ih.1; positivity, fun i => ?_⟩
      rw [OMA.P_mo_221026.v_p p v hvp hp i j _ _ ih.1, ih.2 i]
      by_cases hij : i = j
      · subst hij; simp
      · have : (i < j + 1) ↔ (i < j) := by omega
        simp [hij, this]
  refine ⟨F, fun x => ⟨?_, ?_⟩, ?_⟩
  · simp only [F]
    rw [OMA.P_mo_221026.build_sum, OMA.P_mo_221026.copies_sum]
    have := hSle x
    simp; omega
  · exact OMA.P_mo_221026.build_pos p (A x) hp _ (hbase _) k
  · intro x y hxy
    have hb' := congrArg betti hxy
    funext i
    apply Fin.ext
    have h1 := (hbetti (A x) (n - OMA.P_mo_221026.S p (A x) k) k).2 i
    have h2 := (hbetti (A y) (n - OMA.P_mo_221026.S p (A y) k) k).2 i
    simp only [F] at hb'
    rw [hb', h2] at h1
    simp only [A, Fin.is_lt, if_true, dif_pos i.isLt] at h1
    exact h1.symm
