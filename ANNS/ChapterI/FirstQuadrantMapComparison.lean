module

public import ANNS.ChapterI.FirstQuadrantMaps
public import ANNS.ChapterI.FirstQuadrantAxis
public import ANNS.ChapterI.GradedSubcomplexMapBijective

/-! # Comparing actual total complexes through their exact columns

Positive column exactness and bijectivity on the zero-cycle axis imply
bijectivity of the actual total map. This is the map version of the
finite-diagonal elimination argument used in Appendix A.1.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Function

namespace ANNS.FirstQuadrant.Hom

variable {C D : ℕ → ℕ → Type*}
    [∀ p q,AddCommGroup (C p q)] [∀ p q,Module ℂ (C p q)]
    [∀ p q,AddCommGroup (D p q)] [∀ p q,Module ℂ (D p q)]
    {K : Diagram C} {L : Diagram D} (f : Hom K L)

def axisMap (p : ℕ) : (K.vertical p 0).ker →ₗ[ℂ] (L.vertical p 0).ker :=
  ((f.component p 0).comp (K.vertical p 0).ker.subtype).codRestrict _ (fun x ↦ by
    change L.vertical p 0 (f.component p 0 x.val)=0
    rw [← f.vertical,x.property,map_zero])

theorem edge_spaceMap_bijective (h : ∀ p,Bijective (f.axisMap p)) (m : ℤ) :
    Bijective (K.edge.spaceMap L.edge f.ambient f.ambient_edge m) := by
  by_cases hm : m<0
  · let : Subsingleton (K.edge.space m) := by rw [K.edge_negative m hm]; infer_instance
    let : Subsingleton (L.edge.space m) := by rw [L.edge_negative m hm]; infer_instance
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun _ ↦ ⟨0,Subsingleton.elim _ _⟩⟩
  · lift m to ℕ using (le_of_not_gt hm)
    let eK := K.edgeSpaceEquiv m
    let eL := L.edgeSpaceEquiv m
    have he : K.edge.spaceMap L.edge f.ambient f.ambient_edge m=
        eL.symm.toLinearMap.comp ((f.axisMap m).comp eK.toLinearMap) := by
      apply LinearMap.ext
      intro x
      apply eL.injective
      change eL (K.edge.spaceMap L.edge f.ambient f.ambient_edge m x)=
        eL (eL.symm (f.axisMap m (eK x)))
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [he]
    exact eL.symm.bijective.comp ((h m).comp eK.bijective)

theorem edgeMap_bijective (h : ∀ p,Bijective (f.axisMap p)) (m : ℤ) :
    Bijective (f.edgeMap m) :=
  K.edge.cohomologyMap_bijective L.edge f.ambient f.ambient_d f.ambient_edge
    K.d_square L.d_square (f.edge_spaceMap_bijective h) m

theorem totalMap_bijective (hK : K.ColumnsExact) (hL : L.ColumnsExact)
    (h : ∀ p,Bijective (f.axisMap p)) (m : ℕ) : Bijective (f.totalMap m) := by
  let eK := K.edgeComparisonEquiv hK m
  let eL := L.edgeComparisonEquiv hL m
  have he : f.totalMap m=eL.toLinearMap.comp ((f.edgeMap m).comp eK.symm.toLinearMap) := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := eK.surjective x
    change f.totalMap m (K.edgeComparison m y)=eL (f.edgeMap m (eK.symm (eK y)))
    rw [LinearEquiv.symm_apply_apply]
    exact f.edge_inclusion_natural m y
  rw [he]
  exact eL.bijective.comp ((f.edgeMap_bijective h m).comp eK.symm.bijective)

end ANNS.FirstQuadrant.Hom
