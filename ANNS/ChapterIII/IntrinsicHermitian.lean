module

public import ANNS.ChapterIII.MetricEvaluation

/-! # ANNS III.2.6. Recovery on the complexified tangent and the underlying real metric -/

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

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

open Atlas Atlas.Pure
variable {A : Atlas X} (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n} {x : X}

variable {h}

open Complexification
open scoped TensorProduct

def Metric.pair (a : Metric h) (x : X) :
    letI := h.charted
    TangentSpace 𝓘(ℂ,H n) x → TangentSpace 𝓘(ℂ,H n) x → ℂ :=
  letI := h.charted
  let p := tangentSpaceCastModel 𝓘(ℂ,H n) x
  fun u v ↦ OneOne.h (a.val x) (p u) (p v)

def PositiveForm.complexPair (w : PositiveForm h) (x : X) :
    letI := h.charted
    (ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ,H n) x) → (ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ,H n) x) → ℂ :=
  letI := h.charted
  let t := frame (tangentSpaceCastModel 𝓘(ℝ,H n) x).toLinearEquiv
  fun u v ↦ omega (read (w.val x)) (t u) (t v)

def barT (h : A.Pure n) (x : X) :
    letI := h.charted
    (ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ,H n) x) → (ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ,H n) x) :=
  letI := h.charted
  let t := frame (tangentSpaceCastModel 𝓘(ℝ,H n) x).toLinearEquiv
  fun u ↦ t.symm (bar (t u))

/-- The identification from III.1.1 doubles the Wirtinger basis vectors.
This map uses actual partial derivatives and hence the factor 1/2. -/
def wirtinger (h : A.Pure n) (x : X) :
    letI := h.charted
    TangentSpace 𝓘(ℂ,H n) x → (ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ,H n) x) :=
  letI := h.charted
  fun u ↦ (1/2 : ℂ) • (h.tangent10 x u).val

theorem Metric.recover (a : Metric h) (x : X) :
    letI := h.charted
    ∀ u v : TangentSpace 𝓘(ℂ,H n) x,
      a.pair x u v = -I * a.form.complexPair x (wirtinger h x u) (barT h x (wirtinger h x v)) := by
  let := h.charted
  let t := (tangentSpaceCastModel 𝓘(ℝ,H n) x).toLinearEquiv
  let p := tangentSpaceCastModel 𝓘(ℂ,H n) x
  intro u v
  change OneOne.h (a.val x) (p u) (p v) = -I * omega (read (ppForm singleRow (a.val x)))
    (frame t (wirtinger h x u)) (frame t ((frame t).symm (bar (frame t (wirtinger h x v)))))
  have hw (w : TangentSpace 𝓘(ℂ,H n) x) :
      frame t (wirtinger h x w) = partialZ (p w) := partialZ_coordinates t (p w)
  rw [read_pp,LinearEquiv.apply_symm_apply,hw,hw,h_omega]

def Metric.realPair (a : Metric h) (x : X) :
    letI := h.charted
    TangentSpace 𝓘(ℝ,H n) x → TangentSpace 𝓘(ℝ,H n) x → ℝ :=
  letI := h.charted
  let p := tangentSpaceCastModel 𝓘(ℝ,H n) x
  fun u v ↦ OneOne.g (a.val x) (p u) (p v)

def PositiveForm.evaluate (w : PositiveForm h) (x : X) :
    letI := h.charted
    TangentSpace 𝓘(ℝ,H n) x → TangentSpace 𝓘(ℝ,H n) x → ℂ :=
  letI := h.charted
  let p := tangentSpaceCastModel 𝓘(ℝ,H n) x
  fun u v ↦ realize11 (w.val x) ![p u,p v]

theorem Metric.realPair_eq (a : Metric h) (x : X) :
    letI := h.charted
    ∀ u v : TangentSpace 𝓘(ℝ,H n) x,
      (a.realPair x u v : ℂ) = a.form.evaluate x u (h.complexStructure x v) := by
  let := h.charted
  let t := (tangentSpaceCastModel 𝓘(ℝ,H n) x).toLinearEquiv
  intro u v
  change (OneOne.g (a.val x) (t u) (t v) : ℂ) =
    realize11 (ppForm singleRow (a.val x)) ![t u,t (rotation t v)]
  rw [Complexification.rotation_apply,realize11_apply,g_J (a.property.1 x).isHermitian,J_realIn]
  rfl

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
