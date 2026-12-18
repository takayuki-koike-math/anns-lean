module

public import ANNS.ChapterIII.PointAction
public import ANNS.ChapterIII.PointMapsExt
public import ANNS.ChapterIII.ComplexSpaceMaps

/-! # ANNS III.2.35. The holomorphic endomorphisms of the double point are parametrized by the complex numbers -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace DoublePoint

variable {D E : Opens ℂ}

open Oka TrivSqZeroExt
open scoped DualNumber

open LocalCoordinates

theorem scale_slope (f : point ⟶ point) : scale (slope f) = f := by
  apply ext_global
  intro s
  apply read_inj
  rw [dual_action,dual_action,slope_scale]

def endomorphisms : ℂ ≃ (point ⟶ point) where
  toFun := scale
  invFun := slope
  left_inv := slope_scale
  right_inv := scale_slope

theorem scale_comp (a b : ℂ) : scale a ≫ scale b = scale (b*a) := by
  apply ext_global
  intro s
  apply read_inj
  change read (pull (scale a) (pull (scale b) s)) = _
  rw [dual_action,dual_action,dual_action,slope_scale,slope_scale,slope_scale]
  exact TrivSqZeroExt.ext rfl (mul_assoc _ _ _)

theorem scale_one : scale 1 = 𝟙 point := by
  apply ext_global
  intro s
  apply read_inj
  rw [dual_action,slope_scale,mul_one]
  rfl

abbrev doubleSpace : CpxSp := CpxSp.ofSpace point (complexSpace 1)

def endEquiv : ℂ ≃ (doubleSpace ⟶ doubleSpace) :=
  endomorphisms.trans (CpxSp.definition_2_33 doubleSpace doubleSpace).symm

theorem example_2_35 (a b : ℂ) :
    (scale a).val.base = (scale b).val.base ∧
    pull (scale a) infinitesimal = point.scalar a * infinitesimal ∧
    (pull (scale a) infinitesimal = pull (scale b) infinitesimal ↔ a = b) ∧
    (scale a = scale b ↔ a = b) := by
  refine ⟨same_base _ _,scale_eps a,⟨fun h ↦ ?_,by rintro rfl; rfl⟩,endomorphisms.injective.eq_iff⟩
  exact (slope_scale a).symm.trans
    ((congrArg (fun z ↦ (read z).snd) h).trans (slope_scale b))

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
