module

public import ANNS.ChapterIII.SmoothFiberBundle

/-! # ANNS III.2.18. Evaluation and restriction of currents against actual tests. -/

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

open scoped TensorProduct ComplexConjugate

namespace SmoothCoordinates

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    {h : A.Pure n} (C : SmoothCoordinates h V r) (D : SmoothCoordinates h W s)

variable [T2Space X] [SecondCountableTopology X]

def duality (U : Opens X) :
    letI := h.charted
    letI := C.fiberTopology
    letI := C.topology
    letI := C.fibers
    letI := C.vector
    C.currentSheaf.obj.obj (Opposite.op U) ≃ₗ[ℂ] StrongDual ℂ (C.testCover.OpenTestSpace U) :=
  letI := h.charted
  letI := C.fiberTopology
  letI := C.topology
  letI := C.fibers
  letI := C.vector
  LinearEquiv.refl ℂ _

theorem restriction_eval {U T : Opens X} (i : T ≤ U) (v : C.currentSheaf.obj.obj (Opposite.op U)) :
    letI := h.charted
    letI := C.fiberTopology
    letI := C.topology
    letI := C.fibers
    letI := C.vector
    ∀ φ : C.testCover.OpenTestSpace T,
      C.duality T (C.currentSheaf.obj.map (homOfLE i).op v) φ =
        C.duality U v (C.testCover.openInclusion T U i φ) := fun _ ↦ rfl

end SmoothCoordinates

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
