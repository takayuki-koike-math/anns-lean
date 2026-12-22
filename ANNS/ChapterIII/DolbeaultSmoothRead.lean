module

public import ANNS.ChapterIII.DolbeaultChangeCover
public import ANNS.ChapterIII.CoefficientDifferentiation

/-! # ANNS III.2.115. Every component in any holomorphic frame is a continuous smooth-function-valued map -/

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

open Bidegree.FiberHodge

variable (a : P.Display) (i : Fin r) (d : Alg a.dim →ₗ[ℂ] ℂ)

def smoothRead : C.Global p q →ₗ[ℂ] smooth a where
  toFun v := Bidegree.component d ((C.readForm p q v).val ⟨a,le_top⟩ i)
  map_add' v w := map_add (Bidegree.component d)
    ((C.readForm p q v).val ⟨a,le_top⟩ i) ((C.readForm p q w).val ⟨a,le_top⟩ i)
  map_smul' c v := map_smul (Bidegree.component d) c ((C.readForm p q v).val ⟨a,le_top⟩ i)

theorem smoothRead_eval (v : C.Global p q) (z : a.domain) :
    (C.smoothRead p q a i d v).val z =
      d (Form.point (C.readForm p q v) a (a.e.symm z) i) := by
  rw [Form.point_eq _ _ le_top (a.from_domain z.property),Display.atPoint,a.e.right_inv z.property.1]
  exact component_eval _ d z

theorem smoothRead_continuous : Continuous (C.smoothRead p q a i d) := by
  let : CompleteSpace (smooth a) :=
    completeSpace _ _ (openCompactCover_locally a.domain.isOpen)
  let : ContinuousSMul ℝ (smooth a) := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ (smooth a) :=
    (withSeminorms a.domain.isOpen (openCompactCover a.domain.isOpen)).toLocallyConvexSpace
  let f := C.smoothRead p q a i d
  apply ANNS.FrechetClosedGraph.continuous_of_graph_closed (f.restrictScalars ℝ)
  have hc : IsClosed {z : C.Global p q × smooth a |
      ∀ y : a.domain, z.2.val y.val = (f z.1).val y.val} := by
    simp_rw [ofPred_forall]
    refine isClosed_iInter fun y ↦ isClosed_eq
      ((evaluation a.domain.isOpen (openCompactCover a.domain.isOpen) y.val y.property).continuous.comp
        continuous_snd) ?_
    simp only [f,smoothRead_eval]
    exact (C.point_continuous p q a (a.from_domain y.property) i d).comp continuous_fst
  convert hc using 1
  ext z
  change z.2 = f z.1 ↔ ∀ y : a.domain,z.2.val y.val = (f z.1).val y.val
  refine ⟨fun he y ↦ by rw [he],fun he ↦ ?_⟩
  apply Subtype.ext
  funext y
  by_cases hy : y ∈ a.domain
  · exact he ⟨y,hy⟩
  · rw [z.2.property.2 y hy,(f z.1).property.2 y hy]

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
