module

public import ANNS.ChapterIII.RealRestriction
public import ANNS.ChapterIII.TotalAtPoint

/-! # ANNS III.2.22. Actual scalar values and comparison on arbitrary subopens -/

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

variable {P} (v : P.RealForms U k) (a b : P.Display)

def realAt (x : X) := evaluate (a.cut U).domain (a.e x)
  (v.val ⟨a.cut U,a.cut_in U⟩)

theorem real_read (ha : a.base ≤ U) (hx : x ∈ a.base) :
    realAt v a x = evaluate a.domain (a.e x) (v.val ⟨a,ha⟩) := by
  rw [realAt,v.property.1 _ a _ ha (a.cut_le U)]
  have he : a.e x ∈ (a.cut U).domain := (a.cut U).to_domain ⟨hx,ha hx⟩
  refine ((a.cut U).substitution a (a.cut_le U)).pullForm_apply _ he |>.trans ?_
  change Bidegree.back (Jacobian.hol (a.coords a) (a.e x))
    (evaluate a.domain (a.e (a.e.symm (a.e x))) (v.val ⟨a,ha⟩)) = _
  rw [a.coords_self hx,back_one,a.e.left_inv (a.source hx)]

theorem realAt_smaller (e : T ≤ U) (hx : x ∈ a.base) (ht : x ∈ T) :
    realAt (P.realRes k e v) a x = realAt v a x := by
  have g : (a.cut T).base ≤ (a.cut U).base := inf_le_inf_left _ e
  rw [realAt,P.realRes_apply,realAt,v.property.1 _ (a.cut U) _ (a.cut_in U) g]
  have he : a.e x ∈ (a.cut T).domain := (a.cut T).to_domain ⟨hx,ht⟩
  refine (((a.cut T).substitution (a.cut U) g).pullForm_apply _ he).trans ?_
  change Bidegree.back (Jacobian.hol (a.coords a) (a.e x))
    (evaluate (a.cut U).domain (a.e (a.e.symm (a.e x))) _) = _
  rw [a.coords_self hx,back_one,a.e.left_inv (a.source hx)]

theorem realAt_change (e : a.base ≤ b.base) (ha : a.base ≤ U)
    (hb : b.base ≤ U) (hx : x ∈ a.base) :
    realAt v a x = Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (realAt v b x) := by
  rw [real_read v a ha hx,real_read v b hb (e hx),v.property.1 a b ha hb e]
  refine ((a.substitution b e).pullForm_apply _ (a.to_domain hx)).trans ?_
  rw [show a.coords b (a.e x) = b.e x from congrArg b.e (a.e.left_inv (a.source hx))]

theorem real_ext {v w : P.RealForms U k}
    (h : ∀ (a : P.Display) x, x ∈ a.base → x ∈ U → realAt v a x = realAt w a x) : v = w := by
  apply Subtype.ext
  funext a
  apply Bidegree.evaluate_ext
  intro z hz
  have ha := a.val.from_domain hz
  have e := h a.val _ ha (a.property ha)
  rwa [real_read v _ a.property ha,real_read w _ a.property ha,a.val.e.right_inv hz.1] at e

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
