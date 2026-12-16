module

public import ANNS.ChapterII.StalkHomRepresentatives

/-! # ANNS II.3.103–104. Compare the module stalk of the regular module with the ring stalk. -/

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

def oneGerm (x : X) : stalk (scalars X) x :=
  germ (scalars X) (show x ∈ (⊤ : Opens X) from trivial) (1 : R X ⊤)

theorem oneGerm_at (hu : x ∈ U) : oneGerm x = germ (scalars X) hu (1 : R X U) := by
  have h := germ_res (M := scalars X) (le_top : U ≤ ⊤) (1 : R X ⊤) hu
  exact h.symm.trans (congrArg (germ (scalars X) hu) (map_one (resR (le_top : U ≤ ⊤))))

def fromRing (x : X) : X.presheaf.stalk x →ₗ[X.presheaf.stalk x] stalk (scalars X) x :=
  (LinearMap.id (R := X.presheaf.stalk x)).smulRight (oneGerm x)

theorem fromRing_germ (hu : x ∈ U) (r : R X U) :
    fromRing x (germR hu r) = germ (scalars X) hu r := by
  change germR hu r • oneGerm x = _
  rw [oneGerm_at hu,← germ_smul]
  exact congrArg (germ (scalars X) hu) (mul_one r)

theorem fromRing_bijective (x : X) : Function.Bijective (fromRing x) := by
  constructor
  · intro a b
    obtain ⟨U,_,hu,r,rfl⟩ := X.presheaf.exists_le_germ_eq a
      (show x ∈ (⊤ : Opens X) from trivial)
    obtain ⟨V,_,hv,s,rfl⟩ := X.presheaf.exists_le_germ_eq b hu
    change fromRing x (germR hu r) = fromRing x (germR hv s) → germR hu r = germR hv s
    rw [fromRing_germ,fromRing_germ]
    intro h
    obtain ⟨T,ht,k,l,e⟩ := equal_after hu hv _ _ h
    change resR k r = resR l s at e
    rw [← germR_res k r ht,← germR_res l s ht,e]
  · intro a
    obtain ⟨U,_,hu,r,rfl⟩ := rep (show x ∈ (⊤ : Opens X) from trivial) a
    exact ⟨germR hu r,fromRing_germ hu r⟩

def ringEquiv (x : X) :
    stalk (scalars X) x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x :=
  (LinearEquiv.ofBijective (fromRing x) (fromRing_bijective x)).symm

theorem ringEquiv_germ (hu : x ∈ U) (r : R X U) :
    ringEquiv x (germ (scalars X) hu r) = germR hu r :=
  (ringEquiv x).toEquiv.eq_symm_apply.mp (fromRing_germ hu r).symm

end ANNS.ChapterII.Ringed.StalkHom
