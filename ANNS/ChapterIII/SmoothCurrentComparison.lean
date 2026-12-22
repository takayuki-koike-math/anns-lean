module

public import ANNS.ChapterIII.SingularCurrentOrder

/-! # ANNS III.2.113. Smooth curvature and the distributional lower bound agree in each chart -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

open Plurisubharmonic Plurisubharmonic.Representation
open Fundamental
variable {ε : X → ℝ}

theorem matrix_order_re {S T : OneOne.Mat m} (hs : S.IsHermitian) (ht : T.IsHermitian) :
    (S - T).PosSemidef ↔ ∀ v,(OneOne.h T v v).re ≤ (OneOne.h S v v).re := by
  rw [← lines_iff_posSemidef (hs.sub ht)]
  refine forall_congr' fun v ↦ ?_
  have hi := congrArg Complex.im (h_symm (hs.sub ht) v v)
  rw [Complex.conj_im] at hi
  have he : OneOne.h (S - T) v v = OneOne.h S v v - OneOne.h T v v := by
    simp only [h_matrix, Matrix.sub_mulVec, dotProduct_sub]
  rw [Complex.nonneg_iff,and_iff_left (show 0 = (OneOne.h (S - T) v v).im by linarith),
    he,Complex.sub_re,sub_nonneg]

theorem curvature_levi (a : P.Display) (z : a.domain) :
    curvatureMatrix h a z =
      Levi.hessian (Hypersurface.lift (h.weight a ∘ a.e.symm)) z := by
  rw [curvatureMatrix,h.curvature_of_weight a z.property (h.weight a ∘ a.e.symm)
    EventuallyEq.rfl,read_pp]
  rfl

theorem smooth_lower_iff (hc : Continuous ε) (hp : ∀ x,0 ≤ ε x) :
    SingularLower g (SingularMetric.ofSmooth h) ε ↔
      ∀ a : P.Display,∀ z : a.domain,(curvatureMatrix h a z - lowerMatrix g ε a z).PosSemidef := by
  refine forall_congr' fun a ↦ ?_
  rw [SingularMetric.smooth_weight,smooth_trace_lower_iff
    (h.smooth_weight a) (lowerTrace_continuous g hc a)]
  constructor
  · intro he z
    apply (matrix_order_re (curvature_hermitian h a z)
      (lowerMatrix_pos g hp a z.property).isHermitian).mpr
    intro v
    rw [curvature_levi]
    exact he v _ z.property
  intro he v z hz
  have hl := (matrix_order_re (curvature_hermitian h a ⟨z,hz⟩)
    (lowerMatrix_pos g hp a hz).isHermitian).mp (he ⟨z,hz⟩) v
  rw [curvature_levi] at hl
  exact hl

theorem SingularLower.smooth (hc : Continuous ε) (hp : ∀ x,0 ≤ ε x)
    (hs : SingularLower g (SingularMetric.ofSmooth h) ε) : SmoothCurvatureLower g h ε := by
  intro x
  have he := (smooth_lower_iff g h hc hp).mp hs (Metric.center P b x).val (atCenter P b x)
  rw [lowerMatrix,center_base,show (Metric.center P b x).val.e.symm (atCenter P b x) = x from
    (Metric.center P b x).val.e.left_inv ((Metric.center P b x).val.source (Metric.center_mem P b x))]
    at he
  exact he

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
