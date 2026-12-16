module

public import ANNS.ChapterII.SoftAcyclic

/-! # ANNS II.3.63(iii). A two-member partition and extension by zero -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

variable (F : SheafOfModules.{u} R)

theorem valid_zero (x : X) : (rule R F).valid x 0 := by
  apply (rule R F).congr (valid_family R F (0 : Sec R F ⊤) x trivial)
  refine Filter.Eventually.of_forall fun y ↦ ?_
  rw [family_eq R F _ y trivial]
  exact map_zero (TopCat.Presheaf.germ F.val.presheaf ⊤ y trivial).hom

theorem soft_of_cutoffs (h : ∀ (K : Set X), IsClosed K → ∀ (U : Opens X), K ⊆ U →
    ∀ s : Sec R F U, ∃ t : Sec R F U, (∀ x ∈ K, family R F t x = family R F s x) ∧
      (∀ x ∉ U, ∀ᶠ y in 𝓝 x, family R F t y = 0)) : IsSoft R F := by
  apply (soft_iff_germs R F).mpr
  intro K hk U hu s
  obtain ⟨t,ht,hz⟩ := h K hk U hu s
  have hv (x : X) (_ : x ∈ (⊤ : Opens X)) : (rule R F).valid x (family R F t) := by
    by_cases hx : x ∈ U
    · exact valid_family R F t x hx
    · exact (rule R F).congr (valid_zero R F x) ((hz x hx).mono fun _ he ↦ he.symm)
  obtain ⟨r,hr⟩ := realize R F _ hv
  exact ⟨r,fun x hx ↦ (hr x trivial).trans (ht x hx)⟩

theorem zero_off_support (e : F ⟶ F) {x : X} (hx : x ∉ endSupport R F e) :
    stalkMap R x e = 0 := by
  by_contra h
  exact hx (subset_closure (s := {y | stalkMap R y e ≠ 0}) h)

theorem fine_soft (hf : IsFine R F) : IsSoft R F := by
  apply soft_of_cutoffs R F
  intro K hk U hu s
  let V : ULift.{u} Bool → Opens X := fun i ↦ if i.down then U else ⟨Kᶜ,hk.isOpen_compl⟩
  have hc : iSup V = ⊤ := by
    apply top_unique
    intro x _
    apply Opens.mem_iSup.mpr
    by_cases hx : x ∈ K
    · exact ⟨⟨true⟩,hu hx⟩
    · exact ⟨⟨false⟩,hx⟩
  obtain ⟨e,he,hs⟩ := hf _ V (locallyFinite_of_finite _) hc
  let a := e ⟨true⟩
  let b := e ⟨false⟩
  let t := a.val.app (op U) s
  have sum (x : X) (z : stalkObj R x F) :
      (stalkMap R x a).hom z + (stalkMap R x b).hom z = z := by
    have h := hs x z
    rw [finsum_eq_sum_of_fintype,← Equiv.sum_comp Equiv.ulift.symm,Fintype.sum_bool] at h
    exact h
  refine ⟨t,?_,?_⟩
  · intro x hx
    have hb := zero_off_support R F b (x := x) (fun h ↦ (he ⟨false⟩ h) hx)
    have h := sum x (family R F s x)
    rw [hb,ModuleCat.hom_zero,LinearMap.zero_apply,add_zero] at h
    exact (mapFamily_eq R a s x (hu hx)).symm.trans h
  · intro x hx
    have hn : x ∉ endSupport R F a := fun h ↦ hx (he ⟨true⟩ h)
    have hcl : IsClosed (endSupport R F a) := isClosed_closure
    filter_upwards [hcl.isOpen_compl.mem_nhds hn] with y hy
    by_cases h : y ∈ U
    · have hz := zero_off_support R F a hy
      change family R F (a.val.app (op U) s) y = _
      rw [← mapFamily_eq R a s y h,mapFamily,hz]
      rfl
    · simp [family,h]

theorem proposition_3_63_iii [ParacompactSpace X] [T2Space X] (hf : IsFine R F) :
    IsSoft R F ∧ ∀ q : ℕ, 0 < q → IsZero ((sheafCohomology X R ⊤ q).obj F) :=
  ⟨fine_soft R F hf,proposition_3_63_ii R (fine_soft R F hf)⟩

end SheafModules

end ANNS.ChapterII
