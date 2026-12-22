module

public import ANNS.ChapterIII.PairOpenDescent

/-! # ANNS III.2.71–72. Scalars on a locally ringed space obtained from an open cover -/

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

namespace OverBase

variable {Y : LocallyRingedSpace.{0}} (g : Y ⟶ R.space)

def scalar : ℂ →+* Sections Y ⊤ := (g.c.app (op ⊤)).hom.comp R.scalar

theorem constants (i : T.space ⟶ Y) (f : T ⟶ R) (e : i ≫ g = f.val) (z : ℂ) :
    i.c.app (op ⊤) (scalar (R := R) g z) = T.scalar z := by
  change (i ≫ g).c.app (op ⊤) (R.scalar z) = T.scalar z
  rw [e]
  exact f.property z

theorem residue (i : T.space ⟶ Y) (f : T ⟶ R) (e : i ≫ g = f.val) (x : T.space) :
    Function.Surjective (((Y.Γevaluation (i.base x)).hom).comp (scalar (R := R) g)) := by
  intro a
  obtain ⟨z,hz⟩ := T.residue_surj x (LocallyRingedSpace.residueFieldMap i x a)
  refine ⟨z,?_⟩
  apply (LocallyRingedSpace.residueFieldMap i x).hom.injective
  change LocallyRingedSpace.residueFieldMap i x
      (Y.Γevaluation (i.base x) (scalar (R := R) g z)) = _
  rw [LocallyRingedSpace.Γevaluation_naturality_apply,constants g i f e]
  exact hz

def space (i : T.space ⟶ Y) (j : S.space ⟶ Y)
    (f : T ⟶ R) (k : S ⟶ R) (e : i ≫ g = f.val) (e' : j ≫ g = k.val)
    (h : ∀ y : Y, y ∈ range i.base ∨ y ∈ range j.base) : LocRingSpC where
  space := Y
  scalar := scalar (R := R) g
  residue_surj y := by
    rcases h y with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact residue g i f e x
    · exact residue g j k e' x

end OverBase

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
