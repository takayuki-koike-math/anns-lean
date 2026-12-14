module

public import ANNS.ChapterI.IntegralLinearOpenComplexTotal
public import ANNS.ChapterI.IntegralFirstQuadrantMaps
public import ANNS.ChapterI.IntegralNonnegativeCohomologyMaps

/-! # Naturality of the actual global-to-Cech-total comparison

An actual map of presheaf complexes induces the total map. The global
comparison square is proved on representatives, including degree zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory Set Function TopologicalSpace

namespace ANNS.Integral.LinearOpenComplex
open NativeCechForms ANNS.Integral.LinearOpenPresheaf

universe u v v' w
variable {M : Type u} [TopologicalSpace M]
    (K : ℕ → LinearOpenPresheaf.{u,v} M) (L : ℕ → LinearOpenPresheaf.{u,v'} M)
    (δ : ∀ q,Hom (K q) (K (q+1))) (ε : ∀ q,Hom (L q) (L (q+1)))
    (hδ : ∀ q W x,(δ (q+1)).component W ((δ q).component W x)=0)
    (hε : ∀ q W x,(ε (q+1)).component W ((ε q).component W x)=0)
    (f : ∀ q,Hom (K q) (L q))
    (hf : ∀ q W x,(f (q+1)).component W ((δ q).component W x)=
      (ε q).component W ((f q).component W x))
    {ι : Type w} (U : ι → Opens M)

def diagramHom : FirstQuadrant.Hom (signedDiagram K δ hδ U) (signedDiagram L ε hε U) where
  component p q := (f q).cochainMap U p
  horizontal p q := (f q).cochainMap_coboundary U p
  vertical p q c := by
    change (f (q+1)).cochainMap U p ((-1 : ℤ)^p • differential K δ U p q c)=
      (-1 : ℤ)^p • differential L ε U p q ((f q).cochainMap U p c)
    rw [map_smul]
    congr 1
    funext t
    exact hf q (intersection U t) (c t)

def globalMap (q : ℕ) :
    NonnegativeCohomology.Cohomology (fun p ↦ (δ p).component (ambient U))
      (fun p ↦ hδ p (ambient U)) q →ₗ[ℤ]
    NonnegativeCohomology.Cohomology (fun p ↦ (ε p).component (ambient U))
      (fun p ↦ hε p (ambient U)) q :=
  NonnegativeCohomology.cohomologyMap _ _ _ _ (fun p ↦ (f p).component (ambient U))
    (fun p ↦ hf p (ambient U)) q

variable (hA : ∀ q,(K q).AugmentationExact U) (hB : ∀ q,(L q).AugmentationExact U)

theorem globalGraded_natural (q : ℕ)
    (x : NonnegativeCohomology.Cohomology (fun p ↦ (δ p).component (ambient U))
      (fun p ↦ hδ p (ambient U)) q) :
    globalGradedCohomologyEquiv L ε hε U hB q (globalMap K L δ ε hδ hε f hf U q x)=
      (diagramHom K L δ ε hδ hε f hf U).transpose.edgeMap q
        (globalGradedCohomologyEquiv K δ hδ U hA q x) := by
  refine Quotient.inductionOn x (fun a ↦ ?_)
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  change (globalGradedEquiv L ε hε U hB q ((f q).component (ambient U) a.val)).val=
    (diagramHom K L δ ε hδ hε f hf U).transpose.ambient
      (globalGradedEquiv K δ hδ U hA q a.val).val
  rw [globalGradedEquiv_apply,globalGradedEquiv_apply,FirstQuadrant.Hom.ambient_single]
  exact congrArg (FirstQuadrant.single (fun p q ↦ (L p).Cochain U q) q 0)
    ((f q).cochainMap_augmentation U a.val).symm

variable (hR : ∀ q,(K q).RowsExact U) (hS : ∀ q,(L q).RowsExact U)

theorem globalTotal_natural (q : ℕ)
    (x : NonnegativeCohomology.Cohomology (fun p ↦ (δ p).component (ambient U))
      (fun p ↦ hδ p (ambient U)) q) :
    globalTotalEquiv L ε hε U hB hS q (globalMap K L δ ε hδ hε f hf U q x)=
      (diagramHom K L δ ε hδ hε f hf U).totalMap q
        (globalTotalEquiv K δ hδ U hA hR q x) := by
  change (signedDiagram L ε hε U).oppositeEdgeComparison q
    (globalGradedCohomologyEquiv L ε hε U hB q (globalMap K L δ ε hδ hε f hf U q x))=
      (diagramHom K L δ ε hδ hε f hf U).totalMap q
        ((signedDiagram K δ hδ U).oppositeEdgeComparison q
          (globalGradedCohomologyEquiv K δ hδ U hA q x))
  rw [globalGraded_natural]
  exact ((diagramHom K L δ ε hδ hε f hf U).opposite_inclusion_natural q _).symm

include hA hB hR hS in
theorem globalMap_bijective_of_total (q : ℕ)
    (h : Bijective ((diagramHom K L δ ε hδ hε f hf U).totalMap q)) :
    Bijective (globalMap K L δ ε hδ hε f hf U q) := by
  let eK := globalTotalEquiv K δ hδ U hA hR q
  let eL := globalTotalEquiv L ε hε U hB hS q
  have he : globalMap K L δ ε hδ hε f hf U q=eL.symm.toLinearMap.comp
      (((diagramHom K L δ ε hδ hε f hf U).totalMap q).comp eK.toLinearMap) := by
    apply LinearMap.ext
    intro x
    apply eL.injective
    change eL (globalMap K L δ ε hδ hε f hf U q x)=eL (eL.symm _)
    rw [LinearEquiv.apply_symm_apply]
    exact globalTotal_natural K L δ ε hδ hε f hf U hA hB hR hS q x
  rw [he]
  exact eL.symm.bijective.comp (h.comp eK.bijective)

end ANNS.Integral.LinearOpenComplex
