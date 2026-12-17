module

public import ANNS.ChapterIII.RankJump
public import ANNS.ChapterIII.TrivialLineSheaf
public import ANNS.ChapterIII.BundleFiber

/-! # ANNS III.2.13. Multiplication by z as a morphism of section sheaves -/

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

namespace RankJump

open ProductBundle

set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true
open Modules Descent Descent.Frame Twist.LocalCoordinates TensorStalk

variable {U : Opens ℂ} {z : ℂ}

abbrev O := InternalHom.scalars (InternalHom.space Atlas.line.functions)

def φ : L.sheaf ⟶ L.sheaf := L.map L multiply multiply_hol

def scalarMap : O ⟶ O := (lineIso Atlas.line).inv ≫ φ ≫ (lineIso Atlas.line).hom

def coeff (a : sec L.sheaf U) : Atlas.line.Ring U := coefficient Atlas.line U a

theorem coeff_apply (a : sec L.sheaf U) (y : U) :
    (coeff a).val y = L.predicate.ev a y 0 := coefficient_apply a y

theorem coeff_inj : Injective (coeff (U := U)) := (coefficient Atlas.line U).injective

def sect (f : Atlas.line.Ring U) : sec L.sheaf U := (coefficient Atlas.line U).symm f

theorem coeff_sect (f : Atlas.line.Ring U) : coeff (sect f) = f :=
  (coefficient Atlas.line U).apply_symm_apply f

theorem apply (a : sec L.sheaf U) (y : U) :
    (coeff (φ.val.app (Opposite.op U) a)).val y = y.val * (coeff a).val y := by
  rw [coeff_apply,coeff_apply]
  exact congrFun (L.map_apply L multiply_hol a y) 0

theorem scalar_apply (f : Atlas.line.Ring U) (y : U) :
    (show Atlas.line.Ring U from scalarMap.val.app (Opposite.op U) f).val y =
      y.val * f.val y := by
  change (coeff (φ.val.app (Opposite.op U) (sect f))).val y = _
  rw [apply,coeff_sect]

def coord (U : Opens ℂ) : Atlas.line.Ring U :=
  ofGood Atlas.line U id fun _ _ ↦ line_good.mpr analyticAt_id

theorem multiply_section (a : sec L.sheaf U) :
    coeff (φ.val.app (Opposite.op U) a) = coord U * coeff a :=
  Subtype.ext (funext (apply a))

theorem analytic (a : sec L.sheaf U) (hz : z ∈ U) :
    AnalyticAt ℂ (Atlas.extend (coeff a)) z := line_good.mp (extend_good _ hz)

end RankJump

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
