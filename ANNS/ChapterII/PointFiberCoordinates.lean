module

public import ANNS.ChapterII.PointFiberLinear
public import ANNS.ChapterII.FramePullbackCoefficients

/-! # ANNS II.3.98, II.3.107, II.3.110. Reduce a local basis to a basis of the geometric fiber. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PointFiber

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates PullbackStalk
open Origin (C onePoint)
open scoped TensorProduct
variable {S : LocRingSpC} (f : C.object ⟶ S)

variable {M : Modules.Mod S.space.toRingedSpace} {I : Type} [Fintype I]
    {U V : Opens S.space} (e : InternalHom.Chart M U I) (h : center f ∈ U)

abbrev pointValue := Origin.evalPoint ⊤ ⟨(),True.intro⟩

def readCoord (h : center f ∈ U) :
    sec ((inverse (objRing f)).obj M) ⊤ ≃+ (I → ℂ) :=
  ((FramePullback.chart (objRing f) e).coord (point_le f h)).toAddEquiv.trans
    (AddEquiv.piCongrRight fun _ ↦ pointValue.toAddEquiv)

def coordinates (h : center f ∈ U) :
    letI := onFiber f M
    fiber S (center f) M ≃ₗ[ℂ] (I → ℂ) :=
  letI := onFiber f M
  letI := onPoint f M
  (fiberLinearEquiv f M).trans
    { readCoord f e h with
      map_smul' := fun c z ↦ by
        funext i
        change pointValue (((FramePullback.chart (objRing f) e).coord (point_le f h))
          ((show R C.object.space.toRingedSpace ⊤ from C.scalar c) • z) i) = c * pointValue
            (((FramePullback.chart (objRing f) e).coord (point_le f h)) z i)
        rw [map_smul,Pi.smul_apply,smul_eq_mul,map_mul]
        rfl }

theorem coordinates_germ (h : center f ∈ U) (k : V ≤ U) (hv : center f ∈ V)
    (a : sec M V) (i : I) :
    coordinates f e h (Submodule.Quotient.mk (germ M hv a)) i =
      S.value (U := V) ⟨center f,hv⟩ (e.coord k a i) := by
  change pointValue (((FramePullback.chart (objRing f) e).coord
    ((point_le f hv).trans (FramePullback.le (objRing f) k)))
      (fiberEquiv f M (Submodule.Quotient.mk (germ M hv a))) i) = _
  rw [fiberEquiv_germ,InternalHom.Chart.res _ (FramePullback.le (objRing f) k) (point_le f hv),
    FramePullback.coord (objRing f) e k a]
  let y : (Opens.map f.val.base).obj V := ⟨(),hv⟩
  exact (C.value_point y _).symm.trans (LocRingSpC.remark_3_95 f y (e.coord k a i))

end ANNS.ChapterII.Ringed.PointFiber
