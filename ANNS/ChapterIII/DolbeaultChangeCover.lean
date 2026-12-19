module

public import ANNS.ChapterIII.DolbeaultFrechet

/-! # ANNS III.2.115. The topology is independent of the countable framed cover -/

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

theorem point_continuous (a : P.Display) (ha : x ∈ a.base) (i : Fin r)
    (d : Alg a.dim →ₗ[ℂ] ℂ) :
    Continuous (fun v : C.Global p q ↦ d (Form.point (C.readForm p q v) a x i)) := by
  obtain ⟨j,hj⟩ := C.covers x
  apply ((C.chart_continuous p q j hj a ha i d).comp (C.induced p q).continuous).congr
  intro v
  exact congrArg d (C.record_point p q (C.readForm p q v) hj a ha i)

variable {F : Type} [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
    [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] [CompleteSpace F] [FirstCountableTopology F] [T2Space F]

theorem continuous_of_points (f : F →ₗ[ℂ] C.Global p q)
    (h : ∀ (a : P.Display) (x : X),x ∈ a.base → ∀ (i : Fin r) (d : Alg a.dim →ₗ[ℂ] ℂ),
      Continuous (fun y ↦ d (Form.point (C.readForm p q (f y)) a x i))) :
    Continuous f := by
  apply ANNS.FrechetClosedGraph.continuous_of_graph_closed (f.restrictScalars ℝ)
  have he : ((f.restrictScalars ℝ).graph : Set (F × C.Global p q)) =
      {z | ∀ a : P.Display,∀ x ∈ a.base,∀ i,
        Form.point (C.readForm p q z.2) a x i = Form.point (C.readForm p q (f z.1)) a x i} := by
    ext z
    change z.2 = f z.1 ↔ _
    refine ⟨fun hz _ _ _ _ ↦ by rw [hz],fun hz ↦ (C.readForm p q).injective ?_⟩
    exact Form.point_ext fun a x ha _ i ↦ hz a x ha i
  rw [he]
  simp_rw [ofPred_forall]
  refine isClosed_iInter fun a ↦ isClosed_iInter fun x ↦ isClosed_iInter fun ha ↦
    isClosed_iInter fun i ↦ ?_
  exact closed_eq _ _ (fun d ↦ (C.point_continuous p q a ha i d).comp continuous_snd)
    (fun d ↦ (h a x ha i d).comp continuous_fst)

variable (D : Cover P)

theorem change_continuous :
    Continuous (fun v : C.Global p q ↦ (D.readForm p q).symm (C.readForm p q v)) :=
  D.continuous_of_points p q ((D.readForm p q).symm.toLinearMap.comp (C.readForm p q).toLinearMap)
    (fun a _ hx i d ↦ C.point_continuous p q a hx i d)

def changeCover : C.Global p q ≃L[ℂ] D.Global p q where
  toLinearEquiv := (C.readForm p q).trans (D.readForm p q).symm
  continuous_toFun := C.change_continuous p q D
  continuous_invFun := D.change_continuous p q C

theorem changeCover_eq (v : C.Global p q) :
    D.readForm p q (C.changeCover p q D v) = C.readForm p q v := rfl

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
