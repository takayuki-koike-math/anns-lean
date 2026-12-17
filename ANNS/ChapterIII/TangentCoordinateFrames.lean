module

public import ANNS.ChapterIII.TangentBundleObject
public import ANNS.ChapterIII.DualLocalFrame
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! # ANNS III.2.14. Coordinate derivations and differentials in the two dual frames. -/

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

variable {A : Atlas X} (h : A.Pure n)

open HolBundle.Presentation

def window (p : X) : Opens X := ⟨(h.coord p).source,(h.coord p).open_source⟩

def partialFrame (p : X) : (bundle h).data.Frame (window h p) :=
  (bundle h).data.localFrame p

def dzFrame (p : X) : (cotangent h).data.Frame (window h p) :=
  (cotangent h).data.localFrame p

theorem duality (p : X) (y : window h p) (i j : Fin n) :
    Dual.apply (V := (bundle h).V) y.val ((dzFrame h p).basis y i)
      ((partialFrame h p).basis y j) = if i = j then 1 else 0 :=
  Dual.dual_basis (bundle h).data (i := p) y i j

theorem chart_derivative (p : X) (y : window h p) :
    letI := h.charted
    ∀ v : TangentSpace 𝓘(ℂ,H n) y.val,
      (bundle h).data.read p y.val v =
        tangentSpaceCastModel 𝓘(ℂ,H n) (h.coord p y.val)
          (mfderiv 𝓘(ℂ,H n) 𝓘(ℂ,H n) (h.coord p) y.val v) := by
  let := h.charted
  let := h.complex 1
  intro v
  have e := mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℂ,H n))
    (x := y.val) (y := p) y.property
  rw [(bundle h).data.read_apply (i := p) y.property]
  exact DFunLike.congr_fun e.symm v

theorem dz (p : X) (y : window h p) :
    letI := h.charted
    ∀ (i : Fin n) (v : TangentSpace 𝓘(ℂ,H n) y.val),
      Dual.apply (V := (bundle h).V) y.val ((dzFrame h p).basis y i) v =
        tangentSpaceCastModel 𝓘(ℂ,H n) (h.coord p y.val)
          (mfderiv 𝓘(ℂ,H n) 𝓘(ℂ,H n) (h.coord p) y.val v) i := by
  let := h.charted
  intro i v
  exact (Dual.read_dual (bundle h).data (i := p) y i v).trans
    (congrFun (chart_derivative h p y v) i)

theorem partialZ (p : X) (y : window h p) :
    letI := h.charted
    ∀ i : Fin n,
      tangentSpaceCastModel 𝓘(ℂ,H n) (h.coord p y.val)
        (mfderiv 𝓘(ℂ,H n) 𝓘(ℂ,H n) (h.coord p) y.val ((partialFrame h p).basis y i)) =
        Pi.single i 1 := by
  let := h.charted
  intro i
  exact (chart_derivative h p y _).symm.trans
    (Dual.read_basis (bundle h).data (i := p) y i)

end Tangent

end ANNS.ChapterIII.ComplexGeometry
