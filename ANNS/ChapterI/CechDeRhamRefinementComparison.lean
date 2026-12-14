module

public import ANNS.ChapterI.CechDeRhamRefinement
public import ANNS.ChapterI.DoubleComplexDegreeOneNaturality

/-! # Degree-one de Rham comparison commutes with actual cover refinements

Both maps on cohomology are induced by the actual restrictions. The proof
uses naturality of Appendix A.1 and the proved global and constant edge
identifications; no compatible choices of local primitives are supplied.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff

namespace ANNS.CechDeRham.Refinement
open OpenEuclideanForms OpenFormRestriction

variable {E ι κ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {U : ι → Opens E} {V : κ → Opens E} (R : Refinement U V)

def diagramMorphism : DoubleComplexDegreeOne.Morphism (degreeOneDiagram (F := F) U) (degreeOneDiagram (F := F) V) where
  a := R.forms 0 0
  b := R.forms 0 1
  c := R.forms 1 0
  d := R.forms 0 2
  e := R.forms 1 1
  f := R.forms 2 0
  h₀ a := (R.forms_coboundary 0 0 a).symm
  v₀ a := (R.forms_differential 0 0 a).symm
  h₁ a := (R.forms_coboundary 0 1 a).symm
  vB a := (R.forms_differential 0 1 a).symm
  hC a := (R.forms_coboundary 1 0 a).symm
  v₁ a := (R.forms_differential 1 0 a).symm

def globalCycles (p : ℕ) : OpenDeRham.cycles (F := F) (ambient U) p →ₗ[ℂ]
    OpenDeRham.cycles (F := F) (ambient V) p :=
  ((R.globalForms p).comp (OpenDeRham.cycles (F := F) (ambient U) p).subtype).codRestrict _ (fun a ↦ by
    change d (ambient V) (restriction _ _ R.ambient_le a.val)=0
    rw [restriction_d,show d (ambient U) a.val=0 from a.property,map_zero])

theorem globalCycles_boundaries (p : ℕ) : OpenDeRham.boundaries (F := F) (ambient U) p ≤
    (OpenDeRham.boundaries (F := F) (ambient V) p).comap (R.globalCycles p) := by
  cases p with
  | zero => exact bot_le
  | succ p =>
    rintro _ ⟨a,rfl⟩
    refine ⟨R.globalForms p a,?_⟩
    apply Subtype.ext
    exact restriction_d _ _ R.ambient_le a

def globalCohomology (p : ℕ) : OpenDeRham.Cohomology (F := F) (ambient U) p →ₗ[ℂ]
    OpenDeRham.Cohomology (F := F) (ambient V) p :=
  (OpenDeRham.boundaries (F := F) (ambient U) p).mapQ
    (OpenDeRham.boundaries (F := F) (ambient V) p) (R.globalCycles p) (R.globalCycles_boundaries p)

def constantCycles : ConstantCyclesOne (F := F) U →ₗ[ℂ] ConstantCyclesOne (F := F) V :=
  ((R.constants 1).comp (ConstantCyclesOne (F := F) U).subtype).codRestrict _ (fun a ↦ by
    change constantCoboundary V 1 (R.constants 1 a.val)=0
    rw [← R.constants_coboundary,a.property,map_zero])

theorem constantCycles_boundaries : (constantBoundaryOne (F := F) U).range ≤
    (constantBoundaryOne (F := F) V).range.comap R.constantCycles := by
  rintro _ ⟨a,rfl⟩
  refine ⟨R.constants 0 a,?_⟩
  apply Subtype.ext
  exact (R.constants_coboundary 0 a).symm

def constantH1 : ConstantH1 (F := F) U →ₗ[ℂ] ConstantH1 (F := F) V :=
  (constantBoundaryOne (F := F) U).range.mapQ (constantBoundaryOne (F := F) V).range
    R.constantCycles R.constantCycles_boundaries

theorem globalEdge_natural (q : OpenDeRham.Cohomology (F := F) (ambient U) 1) :
    globalDegreeOneEdgeEquiv V (R.globalCohomology 1 q)=
      (R.diagramMorphism (F := F)).topMap (globalDegreeOneEdgeEquiv U q) := by
  obtain ⟨a,rfl⟩ := OpenDeRham.classOf_surjective (ambient U) 1 q
  change Submodule.Quotient.mk (globalCyclesToEdge V (R.globalCycles 1 a))=
    Submodule.Quotient.mk ((R.diagramMorphism (F := F)).topCycles (globalCyclesToEdge U a))
  congr 1
  apply Subtype.ext
  exact (R.forms_augmentation 1 a.val).symm

theorem constantEdge_natural
    (hU : ∀ t : Fin 2 → ι,IsPreconnected (intersection U t : Set E))
    (hV : ∀ t : Fin 2 → κ,IsPreconnected (intersection V t : Set E))
    (hU₀ : ∀ t : Fin 1 → ι,IsPreconnected (intersection U t : Set E))
    (hV₀ : ∀ t : Fin 1 → κ,IsPreconnected (intersection V t : Set E))
    (q : ConstantH1 (F := F) U) :
    constantDegreeOneEdgeEquiv (F := F) V hV hV₀ (R.constantH1 (F := F) q)=
      (R.diagramMorphism (F := F)).bottomMap (constantDegreeOneEdgeEquiv (F := F) U hU hU₀ q) := by
  obtain ⟨a,rfl⟩ := (constantBoundaryOne (F := F) U).range.mkQ_surjective q
  change Submodule.Quotient.mk (constantCyclesToEdge V (R.constantCycles a))=
    Submodule.Quotient.mk ((R.diagramMorphism (F := F)).bottomCycles (constantCyclesToEdge U a))
  congr 1
  apply Subtype.ext
  exact (R.forms_constantCochain 1 a.val).symm

variable [FiniteDimensional ℝ E] [CompleteSpace F]

theorem firstComparison_natural
    (hU : ∀ t : Fin 2 → ι,IsPreconnected (intersection U t : Set E))
    (hV : ∀ t : Fin 2 → κ,IsPreconnected (intersection V t : Set E))
    (hCU : ∀ t : Fin 1 → ι,(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t))
    (hCV : ∀ t : Fin 1 → κ,(intersection V t : Set E).Nonempty → ContractibleSpace (intersection V t))
    (q : OpenDeRham.Cohomology (F := F) (ambient U) 1) :
    R.constantH1 (F := F) (firstCohomologyGoodCoverEquiv (F := F) U hU hCU q)=
      firstCohomologyGoodCoverEquiv (F := F) V hV hCV (R.globalCohomology 1 q) := by
  let hU₀ := intersection_preconnected_of_contractible U hCU
  let hV₀ := intersection_preconnected_of_contractible V hCV
  apply (constantDegreeOneEdgeEquiv V hV hV₀).injective
  rw [R.constantEdge_natural hU hV hU₀ hV₀]
  simp only [firstCohomologyGoodCoverEquiv,firstCohomologyComparison,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply,globalDegreeOneComparison]
  apply (degreeOneEdgeEquiv V hCV).injective
  rw [LinearEquiv.apply_symm_apply]
  have h := (R.diagramMorphism (F := F)).comparisonEquiv_natural
    (row_exact U 0 0) (column_exact U 0 hCU 0)
    (row_exact V 0 0) (column_exact V 0 hCV 0)
    ((degreeOneEdgeEquiv U hCU).symm (globalDegreeOneEdgeEquiv U q))
  change degreeOneEdgeEquiv V hCV
    ((R.diagramMorphism (F := F)).bottomMap ((degreeOneEdgeEquiv U hCU).symm (globalDegreeOneEdgeEquiv U q)))=
      (R.diagramMorphism (F := F)).topMap
        (degreeOneEdgeEquiv U hCU ((degreeOneEdgeEquiv U hCU).symm (globalDegreeOneEdgeEquiv U q))) at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.trans (R.globalEdge_natural q).symm

end ANNS.CechDeRham.Refinement
