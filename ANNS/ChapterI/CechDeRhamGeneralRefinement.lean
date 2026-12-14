module

public import ANNS.ChapterI.CechDeRhamAllDegrees
public import ANNS.ChapterI.FirstQuadrantMaps
public import ANNS.ChapterI.CechDeRhamRefinementFunctor

/-! # I.8.54: all-degree comparison commutes with actual cover refinements

All maps use the previously constructed actual restrictions and nonempty
tuples. Naturality follows from the actual total inclusions and requires
no compatible choices of primitives or partition functions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.CechDeRham.Refinement

variable {E ι κ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {U : ι → Opens E} {V : κ → Opens E} (R : Refinement U V)

def signedDiagramHom : FirstQuadrant.Hom (signedDiagram (F := F) U) (signedDiagram (F := F) V) where
  component p q := R.forms q p
  horizontal p q := R.forms_coboundary q p
  vertical p q x := by
    change R.forms (q+1) p ((-1 : ℂ)^p • differential U q p x)=
      (-1 : ℂ)^p • differential V q p (R.forms q p x)
    rw [map_smul,R.forms_differential]

def constantCyclesAll (m : ℕ) : NonnegativeCohomology.cycles (constantCoboundary (F := F) U) m →ₗ[ℂ]
    NonnegativeCohomology.cycles (constantCoboundary (F := F) V) m :=
  ((R.constants m).comp (NonnegativeCohomology.cycles (constantCoboundary (F := F) U) m).subtype).codRestrict _
    (fun a ↦ by change constantCoboundary V m (R.constants m a.val)=0; rw [← R.constants_coboundary,a.property,map_zero])

theorem constantCyclesAll_boundaries (m : ℕ) :
    NonnegativeCohomology.boundaries (constantCoboundary (F := F) U)
      (fun q ↦ LinearMap.congr_fun (constantCoboundary_square U q)) m ≤
    (NonnegativeCohomology.boundaries (constantCoboundary (F := F) V)
      (fun q ↦ LinearMap.congr_fun (constantCoboundary_square V q)) m).comap (R.constantCyclesAll m) := by
  cases m with
  | zero => exact bot_le
  | succ m =>
    rintro _ ⟨a,rfl⟩
    exact ⟨R.constants m a,Subtype.ext (R.constants_coboundary m a).symm⟩

def constantCohomology (m : ℕ) : ConstantCohomology (F := F) U m →ₗ[ℂ] ConstantCohomology (F := F) V m :=
  (NonnegativeCohomology.boundaries (constantCoboundary (F := F) U)
    (fun q ↦ LinearMap.congr_fun (constantCoboundary_square U q)) m).mapQ
    (NonnegativeCohomology.boundaries (constantCoboundary (F := F) V)
      (fun q ↦ LinearMap.congr_fun (constantCoboundary_square V q)) m)
    (R.constantCyclesAll m) (R.constantCyclesAll_boundaries m)

theorem globalGraded_natural (m : ℕ) (x : OpenDeRham.Cohomology (F := F) (ambient U) m) :
    globalGradedCohomologyEquiv V m (R.globalCohomology m x)=
      R.signedDiagramHom.transpose.edgeMap m (globalGradedCohomologyEquiv U m x) := by
  obtain ⟨a,rfl⟩ := OpenDeRham.classOf_surjective (ambient U) m x
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  change (globalGradedEquiv V m (R.globalForms m a.val)).val=
    R.signedDiagramHom.transpose.ambient (globalGradedEquiv U m a.val).val
  rw [globalGradedEquiv_apply,globalGradedEquiv_apply,FirstQuadrant.Hom.ambient_single]
  exact congrArg (FirstQuadrant.single (fun p q ↦ Cochain (F := F) V p q) m 0)
    (R.forms_augmentation m a.val).symm

theorem constantGraded_natural
    (hU : ∀ m (t : Fin (m+1) → ι),IsPreconnected (intersection U t : Set E))
    (hV : ∀ m (t : Fin (m+1) → κ),IsPreconnected (intersection V t : Set E))
    (m : ℕ) (x : ConstantCohomology (F := F) U m) :
    constantGradedCohomologyEquiv V hV m (R.constantCohomology m x)=
      R.signedDiagramHom.edgeMap m (constantGradedCohomologyEquiv U hU m x) := by
  obtain ⟨a,rfl⟩ := (NonnegativeCohomology.boundaries (constantCoboundary (F := F) U)
    (fun q ↦ LinearMap.congr_fun (constantCoboundary_square U q)) m).mkQ_surjective x
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  change (constantGradedEquiv V hV m (R.constants m a.val)).val=
    R.signedDiagramHom.ambient (constantGradedEquiv U hU m a.val).val
  rw [constantGradedEquiv_apply,constantGradedEquiv_apply,FirstQuadrant.Hom.ambient_single]
  exact congrArg (FirstQuadrant.single (fun p q ↦ Cochain (F := F) V q p) m 0)
    (R.forms_constantCochain m a.val).symm

variable [FiniteDimensional ℝ E] [CompleteSpace F]

omit [CompleteSpace F] in
theorem globalGeneralTotal_natural (m : ℕ) (x : OpenDeRham.Cohomology (F := F) (ambient U) m) :
    globalGeneralTotalEquiv V m (R.globalCohomology m x)=
      R.signedDiagramHom.totalMap m (globalGeneralTotalEquiv U m x) := by
  change (signedDiagram V).oppositeEdgeComparison m (globalGradedCohomologyEquiv V m (R.globalCohomology m x))=
    R.signedDiagramHom.totalMap m ((signedDiagram U).oppositeEdgeComparison m (globalGradedCohomologyEquiv U m x))
  rw [R.globalGraded_natural]
  exact (R.signedDiagramHom.opposite_inclusion_natural m _).symm

variable
    (hU : ∀ m (t : Fin (m+1) → ι),(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t))
    (hV : ∀ m (t : Fin (m+1) → κ),(intersection V t : Set E).Nonempty → ContractibleSpace (intersection V t))

theorem constantGeneralTotal_natural (m : ℕ) (x : ConstantCohomology (F := F) U m) :
    constantGeneralTotalEquiv V hV m (R.constantCohomology m x)=
      R.signedDiagramHom.totalMap m (constantGeneralTotalEquiv U hU m x) := by
  change (signedDiagram V).edgeComparison m
    (constantGradedCohomologyEquiv V (fun m ↦ intersection_preconnected_of_contractible V (hV m)) m
      (R.constantCohomology m x))=
    R.signedDiagramHom.totalMap m ((signedDiagram U).edgeComparison m
      (constantGradedCohomologyEquiv U (fun m ↦ intersection_preconnected_of_contractible U (hU m)) m x))
  rw [R.constantGraded_natural]
  exact (R.signedDiagramHom.edge_inclusion_natural m _).symm

theorem deRhamCech_natural (m : ℕ) (x : OpenDeRham.Cohomology (F := F) (ambient U) m) :
    R.constantCohomology m (deRhamCechEquiv U hU m x)=
      deRhamCechEquiv V hV m (R.globalCohomology m x) := by
  apply (constantGeneralTotalEquiv V hV m).injective
  rw [R.constantGeneralTotal_natural hU hV,deRhamCechEquiv_via_total,
    deRhamCechEquiv_via_total,R.globalGeneralTotal_natural]

include hU hV in
theorem constantCohomology_independent_goodCover (S : Refinement U V) (m : ℕ) :
    R.constantCohomology (F := F) m=S.constantCohomology m := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (deRhamCechEquiv U hU m).surjective x
  rw [R.deRhamCech_natural hU hV,S.deRhamCech_natural hU hV,
    globalCohomology_independent R S m]

end ANNS.CechDeRham.Refinement
