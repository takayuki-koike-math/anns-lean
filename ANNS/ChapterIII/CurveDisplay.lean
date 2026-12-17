module

public import ANNS.ChapterIII.NativeCoefficient
public import ANNS.ChapterIII.TangentCoordinateFrames
public import ANNS.ChapterIII.ThreeCoefficients

/-! # ANNS III.2.23. The coordinate derivation as a display of the actual tangent bundle -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace Tangent

open HolBundle.Presentation Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open FubiniStudy
open scoped TensorProduct ComplexConjugate ComplexOrder

variable {A : Atlas X} (h : A.Pure 1)

def curveDisplay (p : X) : (bundle h).data.Display :=
  (bundle h).data.display ⟨1,h.coord p⟩ (h.admitted p) (partialFrame h p)

theorem curve_base (p x : X) : x ∈ (curveDisplay h p).base ↔ x ∈ (h.coord p).source :=
  ⟨fun h ↦ h.1,fun h ↦ ⟨h,h⟩⟩

theorem curve_domain (p : X) (z : H 1) :
    z ∈ (curveDisplay h p).domain ↔ z ∈ (h.coord p).target :=
  ⟨fun t ↦ t.1,fun t ↦ ⟨t,(curve_base h p _).mpr ((h.coord p).map_target t)⟩⟩

theorem curve_coeff {p q x : X} (hp : x ∈ (h.coord p).source) (hq : x ∈ (h.coord q).source) :
    (curveDisplay h q).coefficient (curveDisplay h p) 0 0 x =
      h.velocity p q x (Pi.single 0 1) 0 := by
  refine (Metric.native_coeff (L := (bundle h).data) q p hq hp).trans ?_
  simpa [Matrix.mulVec,dotProduct] using congrFun (coordinate h p q hp hq (Pi.single 0 1)) 0

theorem curve_basis (p : X) (y : window h p) :
    letI := h.charted
    tangentSpaceCastModel 𝓘(ℂ,H 1) (h.coord p y.val)
      (mfderiv 𝓘(ℂ,H 1) 𝓘(ℂ,H 1) (h.coord p) y.val
        ((curveDisplay h p).basisVector y.val 0)) = Pi.single 0 1 := by
  let := h.charted
  rw [Display.basisVector,Frame.column _ (show y.val ∈ (curveDisplay h p).T from y.property)]
  exact partialZ h p y 0

end Tangent

end ANNS.ChapterIII.ComplexGeometry
