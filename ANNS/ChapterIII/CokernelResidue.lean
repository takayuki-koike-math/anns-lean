module

public import ANNS.ChapterIII.CokernelComparison

/-! # ANNS III.2.13. A cokernel is the fiber when the stalkwise image is the maximal ideal times the target -/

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

open RankDescent ANNS.ChapterII.Ringed.Descent.Frame
open ANNS.ChapterII.Ringed.InternalHom (space)

open Modules Descent Twist.LocalCoordinates TensorStalk

namespace QuotientStalk

attribute [local instance] PointFiber.fiberModule

variable {S : LocRingSpC} {M N : Modules.Mod S.space.toRingedSpace} (p : S.space) (f : M ⟶ N)

def IsResidue : Prop :=
  ∀ u : stalk N p, (∃ v, pointMap p f v = u) ↔ Presentation.residueZero S p N u

theorem image_ideal (h : IsResidue (S := S) p f) :
    LinearMap.range (pointMap p f) =
      IsLocalRing.maximalIdeal (S.space.presheaf.stalk p) •
        (⊤ : Submodule (S.space.presheaf.stalk p) (stalk N p)) := Submodule.ext h

def residue (h : IsResidue (S := S) p f) :
    PointFiber.fiber S p N ≃ₗ[S.space.presheaf.stalk p] stalk (cokernel f) p :=
  (Submodule.quotEquivOfEq _ _ (image_ideal p f h).symm).trans (comparison f p)

theorem residue_mk (h : IsResidue (S := S) p f) (u : stalk N p) :
    residue p f h (Submodule.Quotient.mk u) = pointMap p (cokernel.π f) u := by
  rw [residue,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,comparison_mk]

abbrev scalars (N : Modules.Mod S.space.toRingedSpace) : Module ℂ (stalk N p) :=
  Module.compHom _ (PointFiber.constantsGerm S p)

def complex (h : IsResidue (S := S) p f) :
    letI := scalars (S := S) p (cokernel f)
    PointFiber.fiber S p N ≃ₗ[ℂ] stalk (cokernel f) p :=
  letI := scalars (S := S) p (cokernel f)
  { (residue p f h).toAddEquiv with
    map_smul' := fun c u ↦ map_smul (residue p f h) (PointFiber.constantsGerm S p c) u }

end QuotientStalk

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
