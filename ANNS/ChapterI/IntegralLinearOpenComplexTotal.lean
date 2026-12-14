module

public import ANNS.ChapterI.IntegralLinearOpenPresheafEquiv
public import ANNS.ChapterI.IntegralFirstQuadrantAxis
public import ANNS.ChapterI.IntegralFirstQuadrantTranspose
public import ANNS.ChapterI.IntegralNonnegativeCohomologyAdapter

/-! # Global sections and the actual Cech total complex

This common construction is used for forms and currents. Exact augmented
rows identify global cohomology with total cohomology in every degree.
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

universe u v w
variable {M : Type u} [TopologicalSpace M]
    (K : ℕ → LinearOpenPresheaf.{u,v} M)
    (δ : ∀ q,Hom (K q) (K (q+1)))
    (hδ : ∀ q W x,(δ (q+1)).component W ((δ q).component W x)=0)
    {ι : Type w} (U : ι → Opens M)

def differential (p q : ℕ) : (K q).Cochain U p →ₗ[ℤ] (K (q+1)).Cochain U p :=
  Hom.cochainMap U (δ q) p

include hδ in
theorem differential_square (p q : ℕ) (c : (K q).Cochain U p) :
    differential K δ U p (q+1) (differential K δ U p q c)=0 := by
  funext t
  exact hδ q (intersection U t) (c t)

def signedDiagram : FirstQuadrant.Diagram (fun p q ↦ (K q).Cochain U p) where
  horizontal p q := (K q).coboundary U p
  vertical p q := (-1 : ℤ)^p • differential K δ U p q
  horizontal_square p q := (K q).coboundary_square U p
  vertical_square p q c := by
    change (-1 : ℤ)^p • differential K δ U p (q+1)
      ((-1 : ℤ)^p • differential K δ U p q c)=0
    rw [map_smul,differential_square K δ hδ,smul_zero,smul_zero]
  anticommute p q c := by
    change (K (q+1)).coboundary U p ((-1 : ℤ)^p • differential K δ U p q c)+
      (-1 : ℤ)^(p+1) • differential K δ U (p+1) q ((K q).coboundary U p c)=0
    rw [map_smul,show differential K δ U (p+1) q ((K q).coboundary U p c)=
      (K (q+1)).coboundary U p (differential K δ U p q c) from
        (δ q).cochainMap_coboundary U p c,pow_succ,mul_neg_one,
      ← add_smul,add_neg_cancel,zero_smul]

theorem signedDiagram_rows (h : ∀ q,(K q).RowsExact U) :
    (signedDiagram K δ hδ U).transpose.ColumnsExact := by
  intro q p c hc
  exact h q p c hc

variable (hA : ∀ q,(K q).AugmentationExact U)

def globalGradedEquiv (q : ℕ) : (K q).obj (ambient U) ≃ₗ[ℤ]
    (signedDiagram K δ hδ U).transpose.edge.space q :=
  ((K q).augmentationEquiv U (hA q)).trans
    ((signedDiagram K δ hδ U).transpose.edgeSpaceEquiv q).symm

theorem globalGradedEquiv_apply (q : ℕ) (a : (K q).obj (ambient U)) :
    (globalGradedEquiv K δ hδ U hA q a).val=
      FirstQuadrant.single (fun p q ↦ (K p).Cochain U q) q 0 ((K q).augmentation U a) := rfl

theorem globalGradedEquiv_d (q : ℕ) (a : (K q).obj (ambient U)) :
    (signedDiagram K δ hδ U).transpose.d (globalGradedEquiv K δ hδ U hA q a).val=
      (globalGradedEquiv K δ hδ U hA (q+1) ((δ q).component (ambient U) a)).val := by
  change (signedDiagram K δ hδ U).transpose.d
    (((signedDiagram K δ hδ U).transpose.edgeSpaceEquiv q).symm
      ((K q).augmentationEquiv U (hA q) a)).val=_
  rw [(signedDiagram K δ hδ U).transpose.d_edgeSingle]
  change FirstQuadrant.single (fun p q ↦ (K p).Cochain U q) (q+1) 0
    ((-1 : ℤ)^0 • differential K δ U 0 q ((K q).augmentation U a))=
    FirstQuadrant.single (fun p q ↦ (K p).Cochain U q) (q+1) 0
      ((K (q+1)).augmentation U ((δ q).component (ambient U) a))
  rw [pow_zero,one_smul]
  exact congrArg _ ((δ q).cochainMap_augmentation U a)

def globalGradedCohomologyEquiv (q : ℕ) :
    NonnegativeCohomology.Cohomology (fun p ↦ (δ p).component (ambient U))
      (fun p ↦ hδ p (ambient U)) q ≃ₗ[ℤ]
        (signedDiagram K δ hδ U).transpose.edge.Cohomology
          (signedDiagram K δ hδ U).transpose.d_square q :=
  NonnegativeCohomology.gradedCohomologyEquiv (fun p ↦ (δ p).component (ambient U))
    (fun p ↦ hδ p (ambient U)) (signedDiagram K δ hδ U).transpose.edge
    (signedDiagram K δ hδ U).transpose.d_square (globalGradedEquiv K δ hδ U hA)
    (globalGradedEquiv_d K δ hδ U hA)
    ((signedDiagram K δ hδ U).transpose.edge_negative (-1) (by norm_num)) q

def globalTotalEquiv (hR : ∀ q,(K q).RowsExact U) (q : ℕ) :
    NonnegativeCohomology.Cohomology (fun p ↦ (δ p).component (ambient U))
      (fun p ↦ hδ p (ambient U)) q ≃ₗ[ℤ]
        (signedDiagram K δ hδ U).total.Cohomology (signedDiagram K δ hδ U).d_square q :=
  (globalGradedCohomologyEquiv K δ hδ U hA q).trans
    ((signedDiagram K δ hδ U).oppositeEdgeComparisonEquiv (signedDiagram_rows K δ hδ U hR) q)

end ANNS.Integral.LinearOpenComplex
