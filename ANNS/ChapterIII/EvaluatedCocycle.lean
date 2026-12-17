module

public import ANNS.ChapterIII.FiberCurvature
public import ANNS.ChapterIII.EvaluateTwoPull

/-! # ANNS III.2.20. Changing both frames and real tangent coordinates. -/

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

open Bidegree.WithFrame.Connection

namespace Metric

variable {P} (h : P.Metric)

variable (a b : P.Inside U) (e : a.val.base ≤ b.val.base)
    (x : X) (ha : x ∈ a.val.base)

def velocity (a b : P.Inside U) (x : X) : H a.val.dim →L[ℝ] H b.val.dim :=
  fderiv ℝ (a.val.coords b.val) (a.val.e x)

def transferMatrix (a b : P.Inside U) (e : a.val.base ≤ b.val.base)
    (x : X) (ha : x ∈ a.val.base) :=
  evalM ⟨_,a.val.to_domain ha⟩ r (a.val.transitionMatrix b.val e)

include ha in
theorem change_point (w : V x) :
    transferMatrix a b e x ha *ᵥ b.val.frame.read x w = a.val.frame.read x w := by
  funext i
  rw [a.val.coefficient_formula b.val (e ha) w i]
  simp only [Matrix.mulVec,dotProduct,transferMatrix,evalM_apply,
    a.val.transition_value b.val e _ _ (a.val.to_domain ha),a.val.e.left_inv (a.val.source ha)]

include ha in
theorem evaluated_change (u v : H a.val.dim) :
    h.atMatrix a x ha u v * transferMatrix a b e x ha =
      transferMatrix a b e x ha * h.atMatrix b x (e ha) (velocity a b x u) (velocity a b x v) := by
  let z : a.val.domain := ⟨_,a.val.to_domain ha⟩
  have hd : a.val.dim = b.val.dim :=
    (Atlas.dim_eq a.val.admitted (a.val.source ha)).symm.trans
      (Atlas.dim_eq b.val.admitted (b.val.source (e ha)))
  have hc := (h.Θ U).change a.val b.val a.property b.property e
  have hm := congrArg (evalMatrix z u v) hc
  have he : (⟨_,(a.val.substitution b.val e).map z.property⟩ : b.val.domain) =
      ⟨_,b.val.to_domain (e ha)⟩ :=
    Subtype.ext (congrArg b.val.e (a.val.e.left_inv (a.val.source ha)))
  rw [Display.transitionForm,evalMatrix_right,evalMatrix_left,
    evalMatrix_pull _ hd _ _ _ (h.theta_type ⟨b.val,b.property⟩),he] at hm
  rw [atMatrix,atMatrix,imaginary,imaginary,Matrix.smul_mul,Matrix.mul_smul]
  exact congrArg (Complex.I • ·) hm

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
