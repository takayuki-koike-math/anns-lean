module

public import ANNS.ChapterIII.DolbeaultChartClosed

/-! # ANNS III.2.115. Completeness and local convexity of the space of smooth forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open ANNS.SmoothFunctions
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace FormTopology
open Positivity Set.powersetCard Topology

namespace Cover
variable (C : Cover P) (p q : ℕ)

@[nolint unusedArguments]
def Global (_C : Cover P) (p q : ℕ) := P.Form ⊤ p q

instance : AddCommGroup (C.Global p q) := inferInstanceAs (AddCommGroup (P.Form ⊤ p q))
instance : Module ℂ (C.Global p q) := inferInstanceAs (Module ℂ (P.Form ⊤ p q))
instance : Module ℝ (C.Global p q) := Module.compHom _ (algebraMap ℝ ℂ)
instance : IsScalarTower ℝ ℂ (C.Global p q) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

def readForm : C.Global p q ≃ₗ[ℂ] P.Form ⊤ p q := LinearEquiv.refl ℂ _

def jetMap : C.Global p q →ₗ[ℂ] C.Family p q :=
  (C.record p q).comp (C.readForm p q).toLinearMap

instance : TopologicalSpace (C.Global p q) :=
  TopologicalSpace.induced (C.jetMap p q) inferInstance

theorem induced : IsInducing (C.jetMap p q) := ⟨rfl⟩

theorem embedding : IsEmbedding (C.jetMap p q) :=
  ⟨C.induced p q,C.record_injective p q⟩

instance : T2Space (C.Global p q) := (C.embedding p q).t2Space
instance : FirstCountableTopology (C.Global p q) := (C.induced p q).firstCountableTopology

theorem jet_topology : IsTopologicalAddGroup (C.Global p q) ∧ ContinuousSMul ℂ (C.Global p q) ∧
    LocallyConvexSpace ℝ (C.Global p q) ∧ PolynormableSpace ℂ (C.Global p q) := by
  let hp := withSeminorms_pi fun j : C.I ↦ withSeminorms_pi fun _ : Fin r ↦
    withSeminorms_pi fun _ : Index p (C.chart j).dim ↦
      withSeminorms_pi fun _ : Index q (C.chart j).dim ↦
        withSeminorms (C.chart j).domain.isOpen (openCompactCover (C.chart j).domain.isOpen)
  have h := (C.induced p q).withSeminorms (f := C.jetMap p q) hp
  exact ⟨h.isTopologicalAddGroup,h.continuousSMul,h.toLocallyConvexSpace,h.toPolynormableSpace⟩

instance : IsTopologicalAddGroup (C.Global p q) := (C.jet_topology p q).1
instance : ContinuousSMul ℂ (C.Global p q) := (C.jet_topology p q).2.1
instance : ContinuousSMul ℝ (C.Global p q) := IsScalarTower.continuousSMul ℂ
instance : LocallyConvexSpace ℝ (C.Global p q) := (C.jet_topology p q).2.2.1
instance : PolynormableSpace ℂ (C.Global p q) := (C.jet_topology p q).2.2.2

instance : UniformSpace (C.Global p q) := IsTopologicalAddGroup.rightUniformSpace _
instance : IsUniformAddGroup (C.Global p q) := isUniformAddGroup_of_addCommGroup

theorem uniformlyInduced : IsUniformInducing (C.jetMap p q) :=
  AddMonoidHom.isUniformInducing_of_isInducing (C.induced p q)

instance : CompleteSpace (C.Global p q) :=
  (C.uniformlyInduced p q).completeSpace (C.range_closed p q).isComplete

theorem frechet : CompleteSpace (C.Global p q) ∧ FirstCountableTopology (C.Global p q) ∧
    T2Space (C.Global p q) ∧ LocallyConvexSpace ℝ (C.Global p q) :=
  ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
