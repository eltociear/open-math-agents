import OMAStatements.S_mo_482882
import Mathlib.Tactic
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace OMA.P_mo_482882
open OMA.S_mo_482882

theorem comm_surj {A B : Type*} [Group A] [Group B] (f : A →* B) (hf : Function.Surjective f)
    (h : commutator A = ⊤) : commutator B = ⊤ := by
  have h1 : Subgroup.map f (commutator A) = commutator B := by
    show Subgroup.map f ⁅(⊤ : Subgroup A), ⊤⁆ = ⁅(⊤ : Subgroup B), ⊤⁆
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective f hf]
  rw [← h1, h, Subgroup.map_top_of_surjective f hf]

theorem map_center_equiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    (Subgroup.center A).map e = Subgroup.center B := by
  ext b
  simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩ g
    have h2 := congrArg e (ha (e.symm g))
    simpa using h2
  · intro hb
    refine ⟨e.symm b, fun g => ?_, by simp⟩
    apply e.injective
    simpa using hb (e g)

theorem simple_center_equiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : IsSimpleGroup (A ⧸ Subgroup.center A)) : IsSimpleGroup (B ⧸ Subgroup.center B) :=
  (QuotientGroup.congr (Subgroup.center A) (Subgroup.center B) e
    (map_center_equiv e)).isSimpleGroup_congr.mp h

theorem centerSubgroup_top (G : Type) [Group G] :
    centerSubgroup (⊤ : Subgroup G) = Subgroup.center G := by
  ext g
  simp only [centerSubgroup, Subgroup.mem_map, Subgroup.mem_center_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩ x
    exact congrArg Subtype.val (hz ⟨x, Subgroup.mem_top x⟩)
  · intro hg
    exact ⟨⟨g, Subgroup.mem_top g⟩, fun x => Subtype.ext (hg x.1), rfl⟩

theorem cent_normal {G : Type} [Group G] (G₀ : Subgroup G) (hn : G₀.Normal) :
    (Subgroup.centralizer (G₀ : Set G)).Normal := by
  constructor
  intro c hc n
  rw [Subgroup.mem_centralizer_iff] at hc ⊢
  intro h hh
  have h1 := hc (n⁻¹ * h * n) (by have := hn.conj_mem h hh n⁻¹; simpa using this)
  calc h * (n * c * n⁻¹) = n * (n⁻¹ * h * n * c) * n⁻¹ := by group
    _ = n * (c * (n⁻¹ * h * n)) * n⁻¹ := by rw [h1]
    _ = n * c * n⁻¹ * h := by group

theorem key_conj {G : Type} [Group G] (G₀ : Subgroup G) (hn : G₀.Normal) (g a b : G)
    (ha : a ∈ G₀) (hb : b ∈ G₀)
    (hc : ∀ h ∈ G₀, g⁻¹ * h * g * h⁻¹ ∈ Subgroup.centralizer (G₀ : Set G)) :
    g⁻¹ * (a * b * a⁻¹ * b⁻¹) * g = a * b * a⁻¹ * b⁻¹ := by
  have L : ∀ c ∈ Subgroup.centralizer (G₀ : Set G), ∀ y ∈ G₀, c * y * c⁻¹ = y := by
    intro c hcc y hy
    rw [← Subgroup.mem_centralizer_iff.mp hcc y hy]
    group
  obtain ⟨ca, hca⟩ : ∃ ca, ca = g⁻¹ * a * g * a⁻¹ := ⟨_, rfl⟩
  obtain ⟨cb, hcb⟩ : ∃ cb, cb = g⁻¹ * b * g * b⁻¹ := ⟨_, rfl⟩
  have hcaC : ca ∈ Subgroup.centralizer (G₀ : Set G) := hca ▸ hc a ha
  have hcbC : cb ∈ Subgroup.centralizer (G₀ : Set G) := hcb ▸ hc b hb
  have hB : cb * b ∈ G₀ := by
    have := hn.conj_mem b hb g⁻¹
    rw [hcb]
    convert this using 1
    group
  have step1 : g⁻¹ * (a * b * a⁻¹ * b⁻¹) * g =
      ca * (a * (cb * b) * a⁻¹) * ca⁻¹ * (cb * b)⁻¹ := by
    rw [hca, hcb]; group
  have step2 : ca * (a * (cb * b) * a⁻¹) * ca⁻¹ = a * (cb * b) * a⁻¹ :=
    L ca hcaC _ (G₀.mul_mem (G₀.mul_mem ha hB) (G₀.inv_mem ha))
  have step3 : a * (cb * b) * a⁻¹ * (cb * b)⁻¹ = a * (cb * (b * a⁻¹ * b⁻¹) * cb⁻¹) := by
    group
  have step4 : cb * (b * a⁻¹ * b⁻¹) * cb⁻¹ = b * a⁻¹ * b⁻¹ :=
    L cb hcbC _ (G₀.mul_mem (G₀.mul_mem hb (G₀.inv_mem ha)) (G₀.inv_mem hb))
  rw [step1, step2, step3, step4]
  group

theorem core {G : Type} [Group G] (G₀ Z : Subgroup G) [hZ : Z.Normal] (hn : G₀.Normal)
    (hperf : commutator G₀ = ⊤) (hcent : Subgroup.centralizer (G₀ : Set G) = Z)
    (hsimp : IsSimpleGroup (G₀ ⧸ Subgroup.center G₀)) : IsAlmostSimpleGroup (G ⧸ Z) := by
  have hker : ∀ g : G₀, (g : G) ∈ Z ↔ g ∈ Subgroup.center G₀ := by
    intro g
    rw [← hcent, Subgroup.mem_centralizer_iff, Subgroup.mem_center_iff]
    constructor
    · intro h x; exact Subtype.ext (h x.1 x.2)
    · intro h x hx; exact congrArg Subtype.val (h ⟨x, hx⟩)
  let φ : G₀ →* (G₀.map (QuotientGroup.mk' Z)) :=
    ((QuotientGroup.mk' Z).comp G₀.subtype).codRestrict (G₀.map (QuotientGroup.mk' Z))
      (fun g => Subgroup.mem_map_of_mem (QuotientGroup.mk' Z) g.2)
  have hφs : Function.Surjective φ := by
    rintro ⟨q, g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, Subtype.ext rfl⟩
  have hφ1 : ∀ g : G₀, φ g = 1 → g ∈ Subgroup.center G₀ := by
    intro g h
    have h2 : ((g : G) : G ⧸ Z) = 1 := congrArg Subtype.val h
    exact (hker g).mp ((QuotientGroup.eq_one_iff (g : G)).mp h2)
  have hex : ∃ g : G₀, g ∉ Subgroup.center G₀ := by
    by_contra hall
    push Not at hall
    have hsub : ∀ q : G₀ ⧸ Subgroup.center G₀, q = 1 := by
      intro q
      refine QuotientGroup.induction_on q (fun g => ?_)
      exact (QuotientGroup.eq_one_iff g).mpr (hall g)
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (G₀ ⧸ Subgroup.center G₀)
    exact hxy ((hsub x).trans (hsub y).symm)
  have hnt : Nontrivial (G₀.map (QuotientGroup.mk' Z)) := by
    obtain ⟨g, hg⟩ := hex
    exact ⟨φ g, 1, fun h => hg (hφ1 g h)⟩
  have hS_simple : IsSimpleGroup (G₀.map (QuotientGroup.mk' Z)) := by
    have hle : Subgroup.center G₀ ≤ φ.ker := by
      intro g hg
      rw [MonoidHom.mem_ker]
      exact Subtype.ext ((QuotientGroup.eq_one_iff (g : G)).mpr ((hker g).mpr hg))
    have hψ : Function.Surjective (QuotientGroup.lift (Subgroup.center G₀) φ hle) := by
      intro s
      obtain ⟨g, hg⟩ := hφs s
      exact ⟨QuotientGroup.mk g, hg⟩
    exact IsSimpleGroup.isSimpleGroup_of_surjective _ hψ
  refine ⟨G₀.map (QuotientGroup.mk' Z), hn.map _ (QuotientGroup.mk'_surjective Z), hS_simple,
    comm_surj φ hφs hperf, ?_⟩
  rw [eq_bot_iff]
  intro q
  refine QuotientGroup.induction_on q (fun g hq => ?_)
  rw [Subgroup.mem_bot]
  rw [Subgroup.mem_centralizer_iff] at hq
  have hc : ∀ h ∈ G₀, g⁻¹ * h * g * h⁻¹ ∈ Subgroup.centralizer (G₀ : Set G) := by
    intro h hh
    rw [hcent]
    have h2 : ((h⁻¹ * g : G) : G ⧸ Z) = ((g * h⁻¹ : G) : G ⧸ Z) :=
      hq (QuotientGroup.mk' Z h⁻¹) (Subgroup.mem_map_of_mem _ (G₀.inv_mem hh))
    rw [QuotientGroup.eq] at h2
    convert h2 using 1
    group
  have hN : commutator G₀ ≤ (Subgroup.centralizer ({g} : Set G)).comap G₀.subtype := by
    show ⁅(⊤ : Subgroup G₀), ⊤⁆ ≤ _
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy, commutatorElement_def]
    simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv]
    have key := key_conj G₀ hn g a b a.2 b.2 hc
    calc g * ((a : G) * b * (a : G)⁻¹ * (b : G)⁻¹)
        = g * (g⁻¹ * ((a : G) * b * (a : G)⁻¹ * (b : G)⁻¹) * g) := by rw [key]
      _ = (a : G) * b * (a : G)⁻¹ * (b : G)⁻¹ * g := by group
  have hg : g ∈ Subgroup.centralizer (G₀ : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have hm : (⟨h, hh⟩ : G₀) ∈ (Subgroup.centralizer ({g} : Set G)).comap G₀.subtype :=
      hN (hperf ▸ Subgroup.mem_top _)
    have hm2 : h ∈ Subgroup.centralizer ({g} : Set G) := hm
    rw [Subgroup.mem_centralizer_iff] at hm2
    exact (hm2 g (Set.mem_singleton g)).symm
  exact (QuotientGroup.eq_one_iff g).mpr (hcent ▸ hg)

end OMA.P_mo_482882

open OMA.S_mo_482882 OMA.P_mo_482882 in
/-- Transport along the isomorphism between the top subgroup and G for the connected case, the quotient by a trivial centre for the centreless case, and for the quotient by the centre the standard argument that an element centralising G0 modulo Z(G0) fixes all commutators of the perfect group G0. -/
theorem OMA.solution : type_of% @OMA.S_mo_482882.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _
    constructor
    · rintro ⟨-, hperf, -, hsimp⟩
      exact ⟨comm_surj (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toMonoidHom
        Subgroup.topEquiv.surjective hperf, simple_center_equiv Subgroup.topEquiv hsimp⟩
    · rintro ⟨hperf, hsimp⟩
      refine ⟨inferInstance, comm_surj (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).symm.toMonoidHom
        Subgroup.topEquiv.symm.surjective hperf, ?_, simple_center_equiv Subgroup.topEquiv.symm hsimp⟩
      rw [Subgroup.coe_top, Subgroup.centralizer_univ, centerSubgroup_top]
  · intro G _ G₀ hc
    have e1 : centerSubgroup G₀ = ⊥ := by
      unfold centerSubgroup
      rw [hc, Subgroup.map_bot]
    have e2 : IsSimpleGroup (G₀ ⧸ Subgroup.center G₀) ↔ IsSimpleGroup G₀ :=
      ((QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot).isSimpleGroup_congr
    unfold IsNearlySimple
    rw [e1, e2]
    tauto
  · rintro G _ G₀ ⟨hn, hperf, hcent, hsimp⟩
    have hZn : (centerSubgroup G₀).Normal := by
      rw [← hcent]; exact cent_normal G₀ hn
    refine ⟨hZn, ?_, ?_⟩
    · rw [← hcent]; exact Subgroup.center_le_centralizer _
    · intro hN
      exact core G₀ (centerSubgroup G₀) hn hperf hcent hsimp
  · rintro G _ ⟨hperf, hsimp⟩
    refine ⟨?_, ?_⟩
    · intro hcomm
      have hsub : ∀ q : G ⧸ Subgroup.center G, q = 1 := by
        intro q
        refine QuotientGroup.induction_on q (fun g => ?_)
        exact (QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_center_iff.mpr (fun x => hcomm x g))
      obtain ⟨x, y, hxy⟩ := exists_pair_ne (G ⧸ Subgroup.center G)
      exact hxy ((hsub x).trans (hsub y).symm)
    · exact core (⊤ : Subgroup G) (Subgroup.center G) inferInstance
        (comm_surj (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).symm.toMonoidHom
          Subgroup.topEquiv.symm.surjective hperf)
        (by rw [Subgroup.coe_top, Subgroup.centralizer_univ])
        (simple_center_equiv Subgroup.topEquiv.symm hsimp)
