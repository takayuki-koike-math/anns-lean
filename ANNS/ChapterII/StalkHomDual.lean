module

public import ANNS.ChapterII.StalkHomIso
public import ANNS.ChapterII.StalkHomScalars
public import ANNS.ChapterII.InternalHomDualMap

/-! # ANNS II.3.103–104. Naturality and the algebraic dual of a finite locally free source at a point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.StalkHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}
    {x : X}
open Twist.LocalCoordinates TensorStalk
open InternalHom (homSheaf dual scalars sections atOpen eval)
attribute [local instance] InternalHom.sectionModule

open InternalHom (pre post dualMap)

theorem action_pre (u : M ⟶ N) (f : stalk (homSheaf N P) x) (v : stalk M x) :
    action M P x (pointMap x (pre u P) f) v = action N P x f (pointMap x u v) := by
  obtain ⟨U,hu,s,a,rfl,rfl⟩ := two f v
  rw [pointMap_germ,pointMap_germ,action_germ,action_germ]
  rfl

theorem action_post (u : N ⟶ P) (f : stalk (homSheaf M N) x) (v : stalk M x) :
    action M P x (pointMap x (post M u) f) v = pointMap x u (action M N x f v) := by
  obtain ⟨U,hu,s,a,rfl,rfl⟩ := two f v
  rw [pointMap_germ,action_germ,action_germ,pointMap_germ]
  rfl

def dualEquiv (h : FiniteLocallyFree M) (x : X) :
    stalk (dual M) x ≃ₗ[X.presheaf.stalk x] Module.Dual (X.presheaf.stalk x) (stalk M x) :=
  (homEquiv h (scalars X) x).trans
    (LinearEquiv.arrowCongr (LinearEquiv.refl _ (stalk M x)) (ringEquiv x))

theorem dualEquiv_apply (h : FiniteLocallyFree M)
    (f : stalk (dual M) x) (v : stalk M x) :
    dualEquiv h x f v = ringEquiv x (action M (scalars X) x f v) := rfl

theorem dualEquiv_germ (h : FiniteLocallyFree M) (hu : x ∈ U)
    (f : sec (dual M) U) (a : sec M U) :
    dualEquiv h x (germ _ hu f) (germ M hu a) = germR hu (eval f le_rfl a) := by
  rw [dualEquiv_apply,action_germ]
  exact ringEquiv_germ hu _

theorem dualEquiv_map (h : FiniteLocallyFree M) (k : FiniteLocallyFree N)
    (u : M ⟶ N) (f : stalk (dual N) x) :
    dualEquiv h x (pointMap x (dualMap u) f) =
      (dualEquiv k x f).comp (pointMap x u) :=
  LinearMap.ext (fun v ↦ congrArg (ringEquiv x) (action_pre u f v))

end ANNS.ChapterII.Ringed.StalkHom
