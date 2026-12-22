module

public import ANNS.ChapterIII.UnitaryFlatGram
public import ANNS.ChapterIII.FormalLaplacians

/-! # ANNS III.2.123. Vanishing of the Chern curvature in every holomorphic display -/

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

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace IsUnitaryFlat
variable {P} (u : P.IsUnitaryFlat)

theorem adapted_eval (a : P.Display) (i : P.I) (x : X)
    (hx : x ∈ a.base) (hi : x ∈ P.U i) (v : Local a.domain) :
    Bidegree.evaluate (adapted a i).domain (a.e x)
      (Bidegree.WithFrame.Connection.pull
        ((adapted a i).substitution a (show (adapted a i).base ≤ a.base from inf_le_left)) v) =
        Bidegree.evaluate a.domain (a.e x) v := by
  have hy := (adapted a i).to_domain (show x ∈ (adapted a i).base from ⟨hx,hi⟩)
  have he : a.coords a (a.e x) = a.e x := congrArg a.e (a.e.left_inv (a.source hx))
  refine (((adapted a i).substitution a (show (adapted a i).base ≤ a.base from inf_le_left)).pullForm_apply
    v hy).trans ?_
  change back (Jacobian.hol (a.coords a) (a.e x)) (Bidegree.evaluate a.domain (a.coords a (a.e x)) v) = _
  rw [a.coords_self hx,back_one,he]

theorem theta_zero (a : P.Inside U) : (u.metric.Θ U).val a = 0 := by
  apply Matrix.ext
  intro j k
  apply Bidegree.evaluate_ext
  intro z hz
  let x := a.val.e.symm z
  have hx := a.val.from_domain hz
  obtain ⟨i,hi⟩ := P.cover x
  let c := adapted a.val i
  have e : c.base ≤ a.val.base := inf_le_left
  have he := u.metric.theta_change c a.val (e.trans a.property) a.property e
  rw [u.theta_frame a.val i, mul_zero,zero_mul] at he
  have hv := adapted_eval a.val i x hx hi ((u.metric.Θ U).val a j k)
  rw [← pullM_apply,he,Matrix.zero_apply,map_zero] at hv
  change (0 : Alg a.val.dim) = Bidegree.evaluate a.val.domain (a.val.e (a.val.e.symm z)) _ at hv
  rw [a.val.e.right_inv hz.1] at hv
  exact hv.symm.trans (map_zero (Bidegree.evaluate _ _)).symm

theorem wedge_zero (U : Opens X) : (u.metric.Θ U).wedge = 0 := by
  apply LinearMap.ext
  intro v
  refine Subtype.ext (funext fun a ↦ ?_)
  change (u.metric.Θ U).val a *ᵥ v.val a = 0
  rw [u.theta_zero,Matrix.zero_mulVec]

theorem d_square (U : Opens X) (v : P.MixedForm U) :
    u.metric.connection.D U (u.metric.connection.D U v) = 0 := by
  rw [u.metric.square,u.wedge_zero,LinearMap.zero_apply]

end IsUnitaryFlat

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
