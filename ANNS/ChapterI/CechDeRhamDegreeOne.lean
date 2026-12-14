module

public import ANNS.ChapterI.DoubleComplexDegreeOne
public import ANNS.ChapterI.CechDeRhamColumns
public import ANNS.ChapterI.CechDeRhamAugmentation
public import ANNS.ChapterI.CechDeRhamConstantDifferential
public import ANNS.ChapterI.OpenDeRhamCohomology

/-! # The actual degree-one Cech-de Rham comparison diagram

All six entries and all arrows are the actual forms, restrictions and exterior
derivatives of the cover. Row exactness is proved by the constructed partition
of unity; column exactness follows from contractibility and the proved smooth
homotopy formula. No algebraic exactness is assumed for this application.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.CechDeRham

variable {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : ι → Opens E)

def degreeOneDiagram : DoubleComplexDegreeOne.Diagram
    (Cochain (F := F) U 0 0) (Cochain (F := F) U 0 1) (Cochain (F := F) U 1 0)
    (Cochain (F := F) U 0 2) (Cochain (F := F) U 1 1) (Cochain (F := F) U 2 0) where
  h₀ := coboundary U 0 0
  v₀ := differential U 0 0
  h₁ := coboundary U 0 1
  vB := differential U 0 1
  hC := coboundary U 1 0
  v₁ := differential U 1 0
  h_square := coboundary_square U 0 0
  v_square := differential_square U 0 0
  commute := by
    apply LinearMap.ext
    exact differential_coboundary U 0 0

local instance : AddCommGroup (degreeOneDiagram (F := F) U).topCycles :=
  (degreeOneDiagram (F := F) U).topCycles.addCommGroup
local instance : Module ℂ (degreeOneDiagram (F := F) U).topCycles :=
  (degreeOneDiagram (F := F) U).topCycles.module

def globalCyclesToEdge : OpenDeRham.cycles (F := F) (ambient U) 1 →ₗ[ℂ]
    (degreeOneDiagram (F := F) U).topCycles :=
  ((augmentation U 1).comp (OpenDeRham.cycles (F := F) (ambient U) 1).subtype).codRestrict _ (fun a ↦ by
    constructor
    · change differential U 1 0 (augmentation U 1 a.val)=0
      rw [augmentation_d]
      rw [show OpenEuclideanForms.d (ambient U) a.val=0 from a.property,map_zero]
    · exact augmentation_closed U 1 a.val)

theorem globalCyclesToEdge_injective : Injective (globalCyclesToEdge (F := F) U) := by
  intro a b h
  apply Subtype.ext
  exact augmentation_injective U 1 (congrArg Subtype.val h)

theorem globalCyclesToEdge_surjective : Surjective (globalCyclesToEdge (F := F) U) := by
  intro c
  let a := (augmentationEquiv (F := F) U 1).symm ⟨c.val,c.property.2⟩
  have ha : augmentation U 1 a=c.val :=
    congrArg Subtype.val ((augmentationEquiv (F := F) U 1).apply_symm_apply ⟨c.val,c.property.2⟩)
  have hda : OpenDeRham.d (ambient U) 1 a=0 := by
    apply augmentation_injective U 2
    change augmentation U 2 (OpenEuclideanForms.d (ambient U) a)=augmentation U 2 0
    rw [map_zero,← augmentation_d,ha]
    exact c.property.1
  exact ⟨⟨a,hda⟩,Subtype.ext ha⟩

def globalCyclesEdgeEquiv : OpenDeRham.cycles (F := F) (ambient U) 1 ≃ₗ[ℂ]
    (degreeOneDiagram (F := F) U).topCycles :=
  LinearEquiv.ofBijective (globalCyclesToEdge U)
    ⟨globalCyclesToEdge_injective U,globalCyclesToEdge_surjective U⟩

theorem globalCyclesEdgeEquiv_boundaries :
    (OpenDeRham.boundaries (F := F) (ambient U) 1).map (globalCyclesEdgeEquiv U).toLinearMap=
      (degreeOneDiagram (F := F) U).topBoundary.range := by
  ext c
  constructor
  · rintro ⟨a,⟨f,rfl⟩,rfl⟩
    refine ⟨⟨augmentation U 0 f,augmentation_closed U 0 f⟩,?_⟩
    apply Subtype.ext
    exact augmentation_d U 0 f
  · rintro ⟨u,rfl⟩
    let f := (augmentationEquiv (F := F) U 0).symm u
    have hf : augmentation U 0 f=u.val :=
      congrArg Subtype.val ((augmentationEquiv (F := F) U 0).apply_symm_apply u)
    refine ⟨OpenDeRham.boundary (ambient U) 0 f,⟨f,rfl⟩,?_⟩
    apply Subtype.ext
    change augmentation U 1 (OpenEuclideanForms.d (ambient U) f)=differential U 0 0 u.val
    rw [← augmentation_d,hf]

def globalDegreeOneEdgeEquiv : OpenDeRham.Cohomology (F := F) (ambient U) 1 ≃ₗ[ℂ]
    (degreeOneDiagram (F := F) U).TopH1 :=
  Submodule.Quotient.equiv _ _ (globalCyclesEdgeEquiv U) (globalCyclesEdgeEquiv_boundaries U)

variable [FiniteDimensional ℝ E] [CompleteSpace F]

def degreeOneEdgeEquiv
    (hU : ∀ t : Fin 1 → ι,(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t)) :
    (degreeOneDiagram (F := F) U).BottomH1 ≃ₗ[ℂ] (degreeOneDiagram (F := F) U).TopH1 :=
  (degreeOneDiagram U).comparisonEquiv (row_exact U 0 0) (column_exact U 0 hU 0)

def globalDegreeOneComparison
    (hU : ∀ t : Fin 1 → ι,(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t)) :
    OpenDeRham.Cohomology (F := F) (ambient U) 1 ≃ₗ[ℂ] (degreeOneDiagram (F := F) U).BottomH1 :=
  (globalDegreeOneEdgeEquiv U).trans (degreeOneEdgeEquiv U hU).symm

end ANNS.CechDeRham
