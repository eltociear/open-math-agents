import OMAStatements.S_mo_253150
import Mathlib

namespace OMA.P_mo_253150
open OMA.S_mo_253150

section alg
variable {G : Type} [Group G]

/-- Relative derived series of a subgroup, inside the ambient group. -/
def D (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | n + 1 => ⁅D H n, D H n⁆

theorem map_ds (H : Subgroup G) (n : ℕ) : (derivedSeries H n).map H.subtype = D H n := by
  induction n with
  | zero =>
    show (derivedSeries H 0).map H.subtype = H
    rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  | succ n ih =>
    rw [derivedSeries_succ, Subgroup.map_commutator, ih]
    rfl

theorem solv_iff (H : Subgroup G) : Group.IsSolvable H ↔ ∃ n, D H n = ⊥ := by
  rw [Group.isSolvable_def]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← map_ds, hn, Subgroup.map_bot]⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← map_ds] at hn
    exact (Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective).mp hn

end alg

section semi
variable {G : Type} [Group G] [TopologicalSpace G]

/-- The closure of a subgroup, as a subgroup. -/
def cl (hL : ∀ a : G, Continuous (fun x : G => a * x))
    (hR : ∀ a : G, Continuous (fun x : G => x * a))
    (hI : Continuous (Inv.inv : G → G)) (H : Subgroup G) : Subgroup G where
  carrier := closure (H : Set G)
  one_mem' := subset_closure H.one_mem
  mul_mem' := by
    intro x y hx hy
    have h1 : ∀ h ∈ (H : Set G), h * y ∈ closure (H : Set G) := fun h hh =>
      map_mem_closure (f := fun z : G => h * z) (hL h) hy (fun z hz => H.mul_mem hh hz)
    have h2 : x * y ∈ closure (closure (H : Set G)) :=
      map_mem_closure (f := fun z : G => z * y) (hR y) hx (fun z hz => h1 z hz)
    rw [closure_closure] at h2
    exact h2
  inv_mem' := by
    intro x hx
    exact map_mem_closure (f := Inv.inv) hI hx (fun z hz => H.inv_mem hz)

variable (hL : ∀ a : G, Continuous (fun x : G => a * x))
  (hR : ∀ a : G, Continuous (fun x : G => x * a))
  (hI : Continuous (Inv.inv : G → G))

include hL hR hI

theorem comm_cl (hC1 : ∀ a : G, Continuous (fun y : G => a * y * a⁻¹ * y⁻¹))
    (hC2 : ∀ a : G, Continuous (fun x : G => x * a * x⁻¹ * a⁻¹))
    (A A0 B B0 : Subgroup G) (hA : A ≤ cl hL hR hI A0) (hB : B ≤ cl hL hR hI B0) :
    ⁅A, B⁆ ≤ cl hL hR hI ⁅A0, B0⁆ := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  have ha' : a ∈ closure (A0 : Set G) := hA ha
  have hb' : b ∈ closure (B0 : Set G) := hB hb
  have h1 : ∀ a0 ∈ (A0 : Set G),
      a0 * b * a0⁻¹ * b⁻¹ ∈ closure ((⁅A0, B0⁆ : Subgroup G) : Set G) := fun a0 ha0 =>
    map_mem_closure (f := fun y : G => a0 * y * a0⁻¹ * y⁻¹) (hC1 a0) hb' (fun z hz => by
      show a0 * z * a0⁻¹ * z⁻¹ ∈ ⁅A0, B0⁆
      rw [← commutatorElement_def]
      exact Subgroup.commutator_mem_commutator ha0 hz)
  have h2 : a * b * a⁻¹ * b⁻¹ ∈ closure (closure ((⁅A0, B0⁆ : Subgroup G) : Set G)) :=
    map_mem_closure (f := fun x : G => x * b * x⁻¹ * b⁻¹) (hC2 b) ha' (fun z hz => h1 z hz)
  rw [closure_closure] at h2
  rw [commutatorElement_def]
  exact h2

theorem D_cl (hC1 : ∀ a : G, Continuous (fun y : G => a * y * a⁻¹ * y⁻¹))
    (hC2 : ∀ a : G, Continuous (fun x : G => x * a * x⁻¹ * a⁻¹)) (H : Subgroup G) (n : ℕ) :
    D (cl hL hR hI H) n ≤ cl hL hR hI (D H n) := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact comm_cl hL hR hI hC1 hC2 _ _ _ _ ih ih

theorem cl_solv [T1Space G] (hC1 : ∀ a : G, Continuous (fun y : G => a * y * a⁻¹ * y⁻¹))
    (hC2 : ∀ a : G, Continuous (fun x : G => x * a * x⁻¹ * a⁻¹)) (H : Subgroup G)
    (h : Group.IsSolvable H) : Group.IsSolvable (cl hL hR hI H) := by
  obtain ⟨n, hn⟩ := (solv_iff H).mp h
  refine (solv_iff _).mpr ⟨n, ?_⟩
  rw [eq_bot_iff]
  have h1 := D_cl hL hR hI hC1 hC2 H n
  rw [hn] at h1
  intro x hx
  have h2 : x ∈ closure (((⊥ : Subgroup G) : Subgroup G) : Set G) := h1 hx
  rw [Subgroup.coe_bot, closure_singleton] at h2
  exact Subgroup.mem_bot.mpr h2

theorem max_iff [T1Space G] (hC1 : ∀ a : G, Continuous (fun y : G => a * y * a⁻¹ * y⁻¹))
    (hC2 : ∀ a : G, Continuous (fun x : G => x * a * x⁻¹ * a⁻¹)) (B : Subgroup G) :
    IsMaximalConnectedSolvable B ↔ IsMaximalClosedConnectedSolvable B := by
  constructor
  · rintro ⟨hconn, hsolv, hmax⟩
    have hK := hmax (cl hL hR hI B) (fun x hx => subset_closure hx) hconn.closure
      (cl_solv hL hR hI hC1 hC2 B hsolv)
    have hc : closure (B : Set G) = (B : Set G) := congrArg (fun S : Subgroup G => (S : Set G)) hK
    exact ⟨closure_eq_iff_isClosed.mp hc, hconn, hsolv, fun H hBH _ hc' hs => hmax H hBH hc' hs⟩
  · rintro ⟨_, hconn, hsolv, hmax⟩
    refine ⟨hconn, hsolv, fun H hBH hc hs => ?_⟩
    have hK := hmax (cl hL hR hI H) (fun x hx => subset_closure (hBH hx)) isClosed_closure
      hc.closure (cl_solv hL hR hI hC1 hC2 H hs)
    refine le_antisymm (fun x hx => ?_) hBH
    have hx' : x ∈ cl hL hR hI H := subset_closure hx
    rw [hK] at hx'
    exact hx'

theorem part1 [T1Space G] (hC1 : ∀ a : G, Continuous (fun y : G => a * y * a⁻¹ * y⁻¹))
    (hC2 : ∀ a : G, Continuous (fun x : G => x * a * x⁻¹ * a⁻¹)) :
    (∀ H : Subgroup G,
      ∃ K : Subgroup G,
        (K : Set G) = closure (H : Set G) ∧
        (IsConnected (H : Set G) → IsConnected (K : Set G)) ∧
        (Group.IsSolvable H → Group.IsSolvable K)) ∧
    (∀ B : Subgroup G,
      IsMaximalConnectedSolvable B ↔ IsMaximalClosedConnectedSolvable B) :=
  ⟨fun H => ⟨cl hL hR hI H, rfl, fun h => h.closure, cl_solv hL hR hI hC1 hC2 H⟩,
    max_iff hL hR hI hC1 hC2⟩

theorem sub_iff [T1Space G] (hC1 : ∀ a : G, Continuous (fun y : G => a * y * a⁻¹ * y⁻¹))
    (hC2 : ∀ a : G, Continuous (fun x : G => x * a * x⁻¹ * a⁻¹)) (S : Subgroup G)
    (B : Subgroup S) :
    IsMaximalConnectedSolvable B ↔ IsMaximalClosedConnectedSolvable B := by
  exact max_iff (G := S)
    (fun a => continuous_induced_rng.mpr ((hL a.1).comp continuous_subtype_val))
    (fun a => continuous_induced_rng.mpr ((hR a.1).comp continuous_subtype_val))
    (continuous_induced_rng.mpr (hI.comp continuous_subtype_val))
    (fun a => continuous_induced_rng.mpr ((hC1 a.1).comp continuous_subtype_val))
    (fun a => continuous_induced_rng.mpr ((hC2 a.1).comp continuous_subtype_val)) B

end semi

section zar
open MvPolynomial
variable {n : ℕ} {k : Type} [CommRing k]

theorem eval_bind (x : Bool × Fin n × Fin n → k)
    (P : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin n × Fin n) k)
    (p : MvPolynomial (Bool × Fin n × Fin n) k) :
    MvPolynomial.eval x (MvPolynomial.bind₁ P p) =
      MvPolynomial.eval (fun c => MvPolynomial.eval x (P c)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p c hp => simp [hp]

/-- Maps whose coordinates are polynomial in the coordinates of the argument. -/
def PolyMap (φ : Matrix.GeneralLinearGroup (Fin n) k → Matrix.GeneralLinearGroup (Fin n) k) :
    Prop :=
  ∃ P : Bool × Fin n × Fin n → MvPolynomial (Bool × Fin n × Fin n) k,
    ∀ g c, glCoords (φ g) c = MvPolynomial.eval (glCoords g) (P c)

theorem poly_cont (φ : Matrix.GeneralLinearGroup (Fin n) k → Matrix.GeneralLinearGroup (Fin n) k)
    (h : PolyMap φ) :
    @Continuous _ _ (glZariskiTopology n k) (glZariskiTopology n k) φ := by
  obtain ⟨P, hP⟩ := h
  apply continuous_generateFrom_iff.mpr
  rintro U ⟨p, rfl⟩
  have e : φ ⁻¹' {g | MvPolynomial.eval (glCoords g) p ≠ 0} =
      {g | MvPolynomial.eval (glCoords g) (MvPolynomial.bind₁ P p) ≠ 0} := by
    ext g
    have hg : glCoords (φ g) = fun c => MvPolynomial.eval (glCoords g) (P c) := funext (hP g)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [eval_bind, hg]
  rw [e]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, rfl⟩

theorem pm_id : PolyMap (fun g : Matrix.GeneralLinearGroup (Fin n) k => g) :=
  ⟨fun c => MvPolynomial.X c, fun g c => by simp⟩

theorem pm_const (a : Matrix.GeneralLinearGroup (Fin n) k) :
    PolyMap (fun _ : Matrix.GeneralLinearGroup (Fin n) k => a) :=
  ⟨fun c => MvPolynomial.C (glCoords a c), fun g c => by simp⟩

theorem pm_inv {φ : Matrix.GeneralLinearGroup (Fin n) k → Matrix.GeneralLinearGroup (Fin n) k}
    (h : PolyMap φ) : PolyMap (fun g => (φ g)⁻¹) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨fun c => P (!c.1, c.2.1, c.2.2), ?_⟩
  rintro g ⟨b, i, j⟩
  rw [← hP]
  cases b <;> rfl

theorem pm_mul {φ ψ : Matrix.GeneralLinearGroup (Fin n) k → Matrix.GeneralLinearGroup (Fin n) k}
    (hφ : PolyMap φ) (hψ : PolyMap ψ) : PolyMap (fun g => φ g * ψ g) := by
  obtain ⟨P, hP⟩ := hφ
  obtain ⟨Q, hQ⟩ := hψ
  refine ⟨fun c => if c.1 then ∑ l : Fin n, P (true, c.2.1, l) * Q (true, l, c.2.2)
    else ∑ l : Fin n, Q (false, c.2.1, l) * P (false, l, c.2.2), ?_⟩
  rintro g ⟨b, i, j⟩
  cases b
  · show glCoords (φ g * ψ g) (false, i, j) =
      MvPolynomial.eval (glCoords g) (∑ l : Fin n, Q (false, i, l) * P (false, l, j))
    rw [map_sum]
    simp only [map_mul, ← hQ, ← hP]
    rfl
  · show glCoords (φ g * ψ g) (true, i, j) =
      MvPolynomial.eval (glCoords g) (∑ l : Fin n, P (true, i, l) * Q (true, l, j))
    rw [map_sum]
    simp only [map_mul, ← hQ, ← hP]
    rfl

theorem zar_t1 : @T1Space (Matrix.GeneralLinearGroup (Fin n) k) (glZariskiTopology n k) := by
  let inst : TopologicalSpace (Matrix.GeneralLinearGroup (Fin n) k) := glZariskiTopology n k
  refine ⟨fun a => ?_⟩
  rw [← isOpen_compl_iff]
  have e : ({a} : Set (Matrix.GeneralLinearGroup (Fin n) k))ᶜ =
      ⋃ c : Bool × Fin n × Fin n, {g | MvPolynomial.eval (glCoords g)
        (MvPolynomial.X c - MvPolynomial.C (glCoords a c)) ≠ 0} := by
    ext g
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_ne_zero]
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      apply hne
      apply Units.ext
      ext i j
      exact hall (true, i, j)
    · rintro ⟨c, hc⟩ rfl
      exact hc rfl
  rw [e]
  exact isOpen_iUnion (fun c => TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, rfl⟩)

theorem zar_main (n : ℕ) (k : Type) [CommRing k] :
    letI : TopologicalSpace (Matrix.GeneralLinearGroup (Fin n) k) := glZariskiTopology n k
    T1Space (Matrix.GeneralLinearGroup (Fin n) k) ∧
    ∀ (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)),
      IsClosed (G : Set (Matrix.GeneralLinearGroup (Fin n) k)) →
      ∀ B : Subgroup G,
        IsMaximalConnectedSolvable B ↔ IsMaximalClosedConnectedSolvable B := by
  let inst : TopologicalSpace (Matrix.GeneralLinearGroup (Fin n) k) := glZariskiTopology n k
  have ht : T1Space (Matrix.GeneralLinearGroup (Fin n) k) := zar_t1
  exact ⟨ht, fun G _ B => sub_iff
    (fun a => poly_cont _ (pm_mul (pm_const a) pm_id))
    (fun a => poly_cont _ (pm_mul pm_id (pm_const a)))
    (poly_cont _ (pm_inv pm_id))
    (fun a => poly_cont _ (pm_mul (pm_mul (pm_mul (pm_const a) pm_id) (pm_const a⁻¹))
      (pm_inv pm_id)))
    (fun a => poly_cont _ (pm_mul (pm_mul (pm_mul pm_id (pm_const a)) (pm_inv pm_id))
      (pm_const a⁻¹)))
    G B⟩

end zar

theorem part4 :
    letI : TopologicalSpace (Equiv.Perm (Fin 5)) := ⊤
    IsTopologicalGroup (Equiv.Perm (Fin 5)) ∧
      IsConnected ((⊥ : Subgroup (Equiv.Perm (Fin 5))) : Set (Equiv.Perm (Fin 5))) ∧
      Group.IsSolvable (⊥ : Subgroup (Equiv.Perm (Fin 5))) ∧
      closure ((⊥ : Subgroup (Equiv.Perm (Fin 5))) : Set (Equiv.Perm (Fin 5))) = Set.univ ∧
      ¬ Group.IsSolvable (⊤ : Subgroup (Equiv.Perm (Fin 5))) := by
  let inst : TopologicalSpace (Equiv.Perm (Fin 5)) := ⊤
  have hA : IsTopologicalGroup (Equiv.Perm (Fin 5)) :=
    { continuous_mul := continuous_top
      continuous_inv := continuous_top }
  have hB : IsConnected ((⊥ : Subgroup (Equiv.Perm (Fin 5))) : Set (Equiv.Perm (Fin 5))) := by
    rw [Subgroup.coe_bot]
    exact isConnected_singleton
  have hC : Group.IsSolvable (⊥ : Subgroup (Equiv.Perm (Fin 5))) :=
    (solv_iff _).mpr ⟨0, rfl⟩
  have hD : closure ((⊥ : Subgroup (Equiv.Perm (Fin 5))) : Set (Equiv.Perm (Fin 5))) =
      Set.univ := by
    rw [Subgroup.coe_bot]
    apply Set.eq_univ_of_forall
    intro x
    rw [mem_closure_iff]
    intro U hU hx
    rcases (TopologicalSpace.isOpen_top_iff U).mp hU with h | h
    · rw [h] at hx
      exact absurd hx (Set.notMem_empty x)
    · rw [h]
      exact ⟨1, Set.mem_univ _, rfl⟩
  have hE : ¬ Group.IsSolvable (⊤ : Subgroup (Equiv.Perm (Fin 5))) := by
    intro h
    have := h
    exact Equiv.Perm.not_isSolvable_fin_5
      (Group.isSolvable_of_isSolvable_injective
        (f := (Subgroup.topEquiv (G := Equiv.Perm (Fin 5))).symm.toMonoidHom)
        (MulEquiv.injective _))
  exact ⟨hA, hB, hC, hD, hE⟩

end OMA.P_mo_253150

open OMA.S_mo_253150 OMA.P_mo_253150 in
/-- The closure of a subgroup is a subgroup by separate continuity; its relative derived series lies in the closures of the derived series of the subgroup, so solvability passes to the closure; the Zariski maps are polynomial in the coordinates, and the indiscrete symmetric group gives the counterexample. -/
theorem OMA.solution : type_of% @OMA.S_mo_253150.main := by
  refine ⟨?_, ?_, zar_main, part4⟩
  · intro G _ _ _ hL hR hI hC1 hC2
    exact part1 hL hR hI hC1 hC2
  · intro G _ _ _ _ B
    exact max_iff (fun a => continuous_const.mul continuous_id)
      (fun a => continuous_id.mul continuous_const) continuous_inv
      (fun a => ((continuous_const.mul continuous_id).mul continuous_const).mul continuous_inv)
      (fun a => ((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const) B
