module

public import ANNS.ChapterIII.StrictProductPair

/-! # ANNS III.2.71–72. Properness of a product with an identity morphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L N : LocRingSpC}
variable (P : Data R T)

def Data.change (Q : Data R S) (φ : S ⟶ T) : Q.obj ⟶ P.obj :=
  P.pair Q.complex Q.left (Q.right ≫ φ)

@[simp] theorem Data.change_left (Q : Data R S) (φ : S ⟶ T) :
    P.change Q φ ≫ P.left = Q.left :=
  P.pair_left _ _ _

@[simp] theorem Data.change_right (Q : Data R S) (φ : S ⟶ T) :
    P.change Q φ ≫ P.right = Q.right ≫ φ :=
  P.pair_right _ _ _

theorem Data.proper (Q : Data R S) (φ : S ⟶ T) (hp : IsProperMap φ.val.base) :
    IsProperMap (P.change Q φ).val.base := by
  have he : ⇑(P.change Q φ).val.base =
      P.homeo.symm ∘ Prod.map id φ.val.base ∘ Q.homeo := by
    funext z
    apply P.homeo.injective
    rw [Function.comp_apply,Homeomorph.apply_symm_apply]
    exact P.coords Q.complex Q.left (Q.right ≫ φ) z
  rw [he]
  exact P.homeo.symm.isProperMap.comp ((isProperMap_id.prodMap hp).comp Q.homeo.isProperMap)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
