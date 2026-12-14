module

public import ANNS.ChapterI.NativeCechAllDegrees
public import ANNS.ChapterI.NativeCechRefinement
public import ANNS.ChapterI.NonnegativeCohomologyMaps
public import ANNS.ChapterI.FirstQuadrantMaps

/-! # Native flat refinements and naturality of the two actual edge inclusions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.NativeCechForms.Refinement
open BundleConnection.Primal NativeCechFlat

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {κ τ : Type*} {U : κ → Opens M} {V : τ → Opens M} (R : Refinement U V)

def signedDiagramHom : FirstQuadrant.Hom (signedDiagram c hc A U) (signedDiagram c hc A V) where
  component p q := R.forms A q p
  horizontal p q := R.forms_coboundary A q p
  vertical p q x := by
    change R.forms A (q+1) p ((-1 : ℂ)^p • differential A (c.nativePrimalConnection hc A) U q p x)=
      (-1 : ℂ)^p • differential A (c.nativePrimalConnection hc A) V q p (R.forms A q p x)
    rw [map_smul,R.forms_differential]

def parallelForms (q : ℕ) : parallelCochains c hc A U q →ₗ[ℂ] parallelCochains c hc A V q :=
  ((R.forms A 0 q).comp (parallelCochains c hc A U q).subtype).codRestrict _ (fun a ↦ by
    change differential A (c.nativePrimalConnection hc A) V 0 q (R.forms A 0 q a.val)=0
    rw [← R.forms_differential,a.property,map_zero])

theorem parallelForms_d (q : ℕ) (a : parallelCochains c hc A U q) :
    R.parallelForms c hc A (q+1) (parallelCoboundary c hc A U q a)=
      parallelCoboundary c hc A V q (R.parallelForms c hc A q a) :=
  Subtype.ext (R.forms_coboundary A 0 q a.val)

def globalCohomology (q : ℕ) : NativeOpenFlat.Cohomology c hc A (ambient U) q →ₗ[ℂ]
    NativeOpenFlat.Cohomology c hc A (ambient V) q :=
  NonnegativeCohomology.cohomologyMap (NativeOpenFlat.d c hc A (ambient U))
    (NativeOpenFlat.d_square c hc A (ambient U)) (NativeOpenFlat.d c hc A (ambient V))
    (NativeOpenFlat.d_square c hc A (ambient V)) (R.globalForms A)
    (R.globalForms_d A (c.nativePrimalConnection hc A)) q

def parallelCohomology (q : ℕ) : ParallelCohomology c hc A U q →ₗ[ℂ] ParallelCohomology c hc A V q :=
  NonnegativeCohomology.cohomologyMap (parallelCoboundary c hc A U) (parallelCoboundary_square c hc A U)
    (parallelCoboundary c hc A V) (parallelCoboundary_square c hc A V)
    (R.parallelForms c hc A) (R.parallelForms_d c hc A) q

theorem globalGraded_natural (m : ℕ) (x : NativeOpenFlat.Cohomology c hc A (ambient U) m) :
    globalGradedCohomologyEquiv c hc A V m (R.globalCohomology c hc A m x)=
      (R.signedDiagramHom c hc A).transpose.edgeMap m (globalGradedCohomologyEquiv c hc A U m x) := by
  refine Quotient.inductionOn x (fun a ↦ ?_)
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  change (globalGradedEquiv c hc A V m (R.globalForms A m a.val)).val=
    (R.signedDiagramHom c hc A).transpose.ambient (globalGradedEquiv c hc A U m a.val).val
  rw [globalGradedEquiv_apply,globalGradedEquiv_apply,FirstQuadrant.Hom.ambient_single]
  exact congrArg (FirstQuadrant.single (fun p q ↦ Cochain A V p q) m 0)
    (R.forms_augmentation A m a.val).symm

theorem parallelGraded_natural (m : ℕ) (x : ParallelCohomology c hc A U m) :
    parallelGradedCohomologyEquiv c hc A V m (R.parallelCohomology c hc A m x)=
      (R.signedDiagramHom c hc A).edgeMap m (parallelGradedCohomologyEquiv c hc A U m x) := by
  refine Quotient.inductionOn x (fun a ↦ ?_)
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  change (parallelGradedEquiv c hc A V m (R.parallelForms c hc A m a.val)).val=
    (R.signedDiagramHom c hc A).ambient (parallelGradedEquiv c hc A U m a.val).val
  rw [parallelGradedEquiv_apply,parallelGradedEquiv_apply,FirstQuadrant.Hom.ambient_single]
  rfl

theorem globalCohomology_independent (S : Refinement U V) (q : ℕ) :
    R.globalCohomology c hc A q=S.globalCohomology c hc A q := rfl

variable [T2Space M] [SigmaCompactSpace M]

theorem globalTotal_natural (m : ℕ) (x : NativeOpenFlat.Cohomology c hc A (ambient U) m) :
    globalGeneralTotalEquiv c hc A V m (R.globalCohomology c hc A m x)=
      (R.signedDiagramHom c hc A).totalMap m (globalGeneralTotalEquiv c hc A U m x) := by
  change (signedDiagram c hc A V).oppositeEdgeComparison m
    (globalGradedCohomologyEquiv c hc A V m (R.globalCohomology c hc A m x))=
      (R.signedDiagramHom c hc A).totalMap m ((signedDiagram c hc A U).oppositeEdgeComparison m
        (globalGradedCohomologyEquiv c hc A U m x))
  rw [R.globalGraded_natural]
  exact ((R.signedDiagramHom c hc A).opposite_inclusion_natural m _).symm

end ANNS.NativeCechForms.Refinement
