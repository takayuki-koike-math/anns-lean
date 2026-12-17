module

public import ANNS.ChapterIII.EvaluatedAdjoint
public import ANNS.ChapterIII.ChernCurvatureTensor

/-! # ANNS III.2.20. The Hermitian endomorphism on the original fiber, evaluated on two real tangent vectors. -/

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

open Complex

variable (a : P.Inside U) (z : a.val.domain) (u v : H a.val.dim)

def imaginary : Matrix (Fin r) (Fin r) ℂ :=
  Complex.I • evalMatrix z u v ((h.Θ U).val a)

theorem imaginary_adj :
    (h.imaginary a z u v)ᴴ * evalM z r (h.M a.val) =
      evalM z r (h.M a.val) * h.imaginary a z u v :=
  times_I_hermitian (skew_evaluation z u v (h.theta_type a) (M := h.M a.val) (h.skew a))

def endomorphism : Module.End ℂ (V (a.val.e.symm z)) :=
  (a.val.frame.write (a.val.e.symm z)).comp ((Matrix.toLin' (h.imaginary a z u v)).comp (a.val.frame.read (a.val.e.symm z)))

theorem endomorphism_apply (w : V (a.val.e.symm z)) :
    h.endomorphism a z u v w = a.val.frame.write _ (h.imaginary a z u v *ᵥ a.val.frame.read _ w) :=
  rfl

theorem on_frame (w : H r) :
    h.endomorphism a z u v (a.val.frame.write _ w) =
      a.val.frame.write _ (h.imaginary a z u v *ᵥ w) := by
  rw [h.endomorphism_apply,a.val.frame.read_write (a.val.valid (a.val.from_domain z.property))]

theorem curvature_hermitian (s t : V (a.val.e.symm z)) :
    h.form _ (h.endomorphism a z u v s) t = h.form _ s (h.endomorphism a z u v t) := by
  have e := a.val.valid (a.val.from_domain z.property)
  rw [← a.val.frame.write_read e s,← a.val.frame.write_read e t,
    h.on_frame,h.on_frame,h.frame_pair,h.frame_pair]
  exact hermitian_vectors (h.imaginary_adj a z u v) _ _

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
