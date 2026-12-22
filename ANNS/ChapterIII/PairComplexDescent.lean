module

public import ANNS.ChapterIII.PairRingedSpace

/-! # ANNS III.2.71–72. Descent with the complex scalar structure -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}

theorem open_germ (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (x : T.space) {s t : Sections R.space ⊤}
    (h : i.val.c.app (op ⊤) s = i.val.c.app (op ⊤) t) :
    R.space.presheaf.germ ⊤ (i.val.base x) trivial s =
      R.space.presheaf.germ ⊤ (i.val.base x) trivial t := by
  have : IsIso (i.val.stalkMap x) := inferInstanceAs (IsIso (i.val.toHom.stalkMap x))
  apply (asIso (i.val.stalkMap x)).commRingCatIsoToRingEquiv.injective
  exact (PresheafedSpace.stalkMap_germ_apply i.val.toHom ⊤ x trivial s).trans
    ((congrArg (fun a => T.space.presheaf.germ ((Opens.map i.val.base).obj ⊤) x trivial a) h).trans
      (PresheafedSpace.stalkMap_germ_apply i.val.toHom ⊤ x trivial t).symm)

theorem sections_ext (i : T ⟶ R) (j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion j.val]
    (h : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range j.val.base)
    {s t : Sections R.space ⊤} (a : i.val.c.app (op ⊤) s = i.val.c.app (op ⊤) t)
    (b : j.val.c.app (op ⊤) s = j.val.c.app (op ⊤) t) : s = t := by
  apply TopCat.Presheaf.section_ext R.space.sheaf ⊤
  intro x _
  rcases h x with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · exact open_germ i y a
  · exact open_germ j y b

namespace Union

variable {i : C ⟶ T} {j : C ⟶ S} (Y : Union i j)

theorem descend (f : T ⟶ R) (g : S ⟶ R) (e : i ≫ f = j ≫ g) :
    ∃! u : Y.total ⟶ R, Y.left ≫ u = f ∧ Y.right ≫ u = g := by
  obtain ⟨u,hl,hr⟩ := Y.desc f.val g.val (congrArg Subtype.val e)
  have hl' := Y.left_open
  have hr' := Y.right_open
  have h : Compatible Y.total R u := by
    intro z
    apply sections_ext Y.left Y.right Y.cover
    · exact (OverBase.constants u Y.left.val f hl z).trans (Y.left.property z).symm
    · exact (OverBase.constants u Y.right.val g hr z).trans (Y.right.property z).symm
  let v : Y.total ⟶ R := ⟨u,h⟩
  have hlv : Y.left ≫ v = f := Subtype.ext hl
  have hrv : Y.right ≫ v = g := Subtype.ext hr
  exact ⟨v,⟨hlv,hrv⟩,fun _ hv => Y.hom_ext (hv.1.trans hlv.symm) (hv.2.trans hrv.symm)⟩

end Union

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
