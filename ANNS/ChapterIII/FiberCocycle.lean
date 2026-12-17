module

public import ANNS.ChapterIII.EvaluatedCocycle

/-! # ANNS III.2.20. Frame-independent curvature endomorphisms on arbitrary overlaps. -/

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

variable (a b : P.Inside U) (x : X) (ha : x ∈ a.val.base)

include ha in
theorem atFiber_change (e : a.val.base ≤ b.val.base) (u v : H a.val.dim) :
    h.atFiber a x ha u v =
      h.atFiber b x (e ha) (velocity a b x u) (velocity a b x v) := by
  apply LinearMap.ext
  intro s
  apply Function.LeftInverse.injective (a.val.frame.write_read (a.val.valid ha))
  rw [← change_point a b e x ha (h.atFiber b _ _ _ _ _),
    h.atFiber_apply,h.atFiber_apply,a.val.frame.read_write (a.val.valid ha),
    b.val.frame.read_write (b.val.valid (e ha)),← change_point a b e x ha s,
    Matrix.mulVec_mulVec,h.evaluated_change a b e x ha,← Matrix.mulVec_mulVec]

include ha in
theorem velocity_self (u : H a.val.dim) : velocity a a x u = u := by
  have he : a.val.coords a.val =ᶠ[𝓝 (a.val.e x)] id :=
    (a.val.e.open_target.eventually_mem (a.val.to_domain ha).1).mono fun _ hy ↦
      a.val.e.right_inv hy
  rw [velocity,he.fderiv_eq,fderiv_id]
  rfl

include ha in
theorem atFiber_overlap (hb : x ∈ b.val.base) (u v : H a.val.dim) :
    h.atFiber a x ha u v =
      h.atFiber b x hb (velocity a b x u) (velocity a b x v) := by
  let c : P.Inside U := ⟨a.val.cut b.val.base,(a.val.cut_le _).trans a.property⟩
  have hc : x ∈ c.val.base := ⟨ha,hb⟩
  have e := h.atFiber_change c a x hc (a.val.cut_le _) u v
  rw [show velocity c a x u = u from velocity_self a x ha u,
    show velocity c a x v = v from velocity_self a x ha v] at e
  exact e.symm.trans (h.atFiber_change c b x hc (a.val.cut_in _) u v)

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
