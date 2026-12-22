module

public import ANNS.ChapterIII.PairScalarStructure

/-! # ANNS III.2.71–72. A two-chart presentation over a complex ringed base -/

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

/-- The union remembers the descent property for the underlying locally ringed
spaces. Scalars have been fixed by the given common map to a base. -/
structure Union (i : C ⟶ T) (j : C ⟶ S) where
  total : LocRingSpC
  left : T ⟶ total
  right : S ⟶ total
  left_open : LocallyRingedSpace.IsOpenImmersion left.val
  right_open : LocallyRingedSpace.IsOpenImmersion right.val
  condition : i ≫ left = j ≫ right
  cover : ∀ x : total.space, x ∈ range left.val.base ∨ x ∈ range right.val.base
  desc : ∀ {W : LocallyRingedSpace.{0}} (f : T.space ⟶ W) (g : S.space ⟶ W),
    i.val ≫ f = j.val ≫ g → ∃ u : total.space ⟶ W, left.val ≫ u = f ∧ right.val ≫ u = g
  ext : ∀ {W : LocallyRingedSpace.{0}} (a b : total.space ⟶ W),
    left.val ≫ a = left.val ≫ b → right.val ≫ a = right.val ≫ b → a = b

theorem union_exists (i : C ⟶ T) (j : C ⟶ S) [LocallyRingedSpace.IsOpenImmersion i.val]
    [LocallyRingedSpace.IsOpenImmersion j.val] (f : T ⟶ R) (g : S ⟶ R) (e : i ≫ f = j ≫ g) :
    Nonempty (Union i j) := by
  have h : i.val ≫ f.val = j.val ≫ g.val := congrArg Subtype.val e
  let l := OpenPair.left i.val j.val
  let r := OpenPair.right i.val j.val
  let u := OpenPair.desc i.val j.val f.val g.val h
  have hl : l ≫ u = f.val := OpenPair.left_desc _ _ _ _ h
  have hr : r ≫ u = g.val := OpenPair.right_desc _ _ _ _ h
  let Y := OverBase.space u l r f g hl hr (OpenPair.cover _ _)
  let l' : T ⟶ Y := ⟨l,OverBase.constants u l f hl⟩
  let r' : S ⟶ Y := ⟨r,OverBase.constants u r g hr⟩
  refine ⟨Y,l',r',OpenPair.left_open _ _,OpenPair.right_open _ _,?_,OpenPair.cover _ _,?_,?_⟩
  · exact Subtype.ext (OpenPair.condition i.val j.val)
  · intro W a b w
    exact ⟨OpenPair.desc i.val j.val a b w,OpenPair.left_desc _ _ _ _ w,
      OpenPair.right_desc _ _ _ _ w⟩
  · intro W a b hl hr
    exact OpenPair.ext i.val j.val hl hr

namespace Union

variable {i : C ⟶ T} {j : C ⟶ S} (Y : Union i j)

theorem hom_ext {a b : Y.total ⟶ L} (hl : Y.left ≫ a = Y.left ≫ b)
    (hr : Y.right ≫ a = Y.right ≫ b) : a = b :=
  Subtype.ext (Y.ext _ _ (congrArg Subtype.val hl) (congrArg Subtype.val hr))

end Union

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
