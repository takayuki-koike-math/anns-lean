module

public import ANNS.ChapterIII.CurvatureOnVectors

/-! # ANNS III.2.20. The Hermitian curvature at a base point in arbitrary frame coordinates. -/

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

variable (a : P.Inside U) (x : X) (ha : x ∈ a.val.base) (u v : H a.val.dim)

def atMatrix (a : P.Inside U) (x : X) (ha : x ∈ a.val.base) (u v : H a.val.dim) :=
  h.imaginary a ⟨_,a.val.to_domain ha⟩ u v

def atFiber : Module.End ℂ (V x) :=
  (a.val.frame.write x).comp
    ((Matrix.toLin' (h.atMatrix a x ha u v)).comp (a.val.frame.read x))

theorem atFiber_apply (s : V x) :
    h.atFiber a x ha u v s = a.val.frame.write x (h.atMatrix a x ha u v *ᵥ a.val.frame.read x s) :=
  rfl

theorem atFiber_hermitian (s t : V x) :
    h.form x (h.atFiber a x ha u v s) t = h.form x s (h.atFiber a x ha u v t) := by
  let z : a.val.domain := ⟨_,a.val.to_domain ha⟩
  have he : a.val.e.symm z = x := a.val.e.left_inv (a.val.source ha)
  let R (y : X) := (a.val.frame.write y).comp
    ((Matrix.toLin' (h.imaginary a z u v)).comp (a.val.frame.read y))
  have hermitian : ∀ w t : V (a.val.e.symm z),
      h.form _ (R _ w) t = h.form _ w (R _ t) :=
    h.curvature_hermitian a z u v
  rw [he] at hermitian
  exact hermitian s t

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
