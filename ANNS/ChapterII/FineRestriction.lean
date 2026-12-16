module

public import ANNS.ChapterII.SmoothModulesFine
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-! # ANNS II.3.66. Change of scalars for the terms of a resolution -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

variable {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (α : R ⟶ S)
    (F : SheafOfModules.{u} S)

theorem soft_restrict (h : IsSoft S F) :
    IsSoft R ((SheafOfModules.restrictScalars α).obj F) := h

theorem support_restrict (f : F ⟶ F) :
    endSupport R _ ((SheafOfModules.restrictScalars α).map f) ⊆ endSupport S F f := by
  apply closure_mono
  intro x h he
  apply h
  apply ModuleCat.hom_ext
  ext z
  exact ConcreteCategory.congr_hom he z

theorem fine_restrict (h : IsFine S F) :
    IsFine R ((SheafOfModules.restrictScalars α).obj F) := by
  intro ι U hl hu
  obtain ⟨e,he,hs⟩ := h ι U hl hu
  refine ⟨fun i ↦ (SheafOfModules.restrictScalars α).map (e i),
    fun i ↦ (support_restrict R α F (e i)).trans (he i),?_⟩
  exact fun x z ↦ hs x z

theorem remark_3_66 [T2Space X] [ParacompactSpace X] (h : IsFine S F) :
    let G := (SheafOfModules.restrictScalars α).obj F
    IsFine R G ∧ IsSoft R G ∧ ∀ q : ℕ, 0 < q → IsZero ((sheafCohomology X R ⊤ q).obj G) :=
  ⟨fine_restrict R α F h,proposition_3_63_iii _ _ (fine_restrict R α F h)⟩

theorem soft_of_iso {A B : SheafOfModules.{u} R} (e : A ≅ B) (h : IsSoft R A) :
    IsSoft R B := by
  apply (soft_iff_germs R B).mpr
  intro K hk U hu s
  obtain ⟨t,ht⟩ := (soft_iff_germs R A).mp h K hk U hu (e.inv.val.app _ s)
  refine ⟨e.hom.val.app _ t,fun x hx ↦ ?_⟩
  have hsec : e.hom.val.app (op U) (e.inv.val.app (op U) s) = s := by
    have hh := congrArg (fun f : B ⟶ B ↦ f.val.app (op U) s) e.inv_hom_id
    exact hh
  rw [← mapFamily_eq R e.hom t x trivial]
  exact (congrArg (stalkMap R x e.hom).hom (ht x hx)).trans
    ((mapFamily_eq R e.hom _ x (hu hx)).trans (congrArg (fun z ↦ family R B (U := U) z x) hsec))

end SheafModules

end ANNS.ChapterII
