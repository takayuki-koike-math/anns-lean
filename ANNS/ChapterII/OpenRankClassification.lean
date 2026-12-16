module

public import ANNS.ChapterII.OpenRankSurjective
public import ANNS.ChapterII.OpenRankCategory

/-! # ANNS II.3.103. Classify all finite locally free sheaves by rank and fixed-rank classes on its fibers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.OpenRank

open SheafModules.CompactMV.Intrinsic (ambient inc onRing)
open Modules hiding ambient inc
open Descent Descent.Frame RankDescent
universe u
variable {X : RingedSpace.{u}} {W U T D : Opens X}
    {G : (TopCat.of W).Sheaf CommRingCat.{u}}
    {M N : Modules.Mod X} {r s : ℕ}

abbrev restrictedRing (W : Opens X) : (TopCat.of W).Sheaf CommRingCat.{u} := W.sheafRestrict.obj X.sheaf

def canonical (W : Opens X) :
    onRing (ring X) W ≅ ring (subspace (restrictedRing W)) := Iso.refl _

variable [∀ x : X, Nontrivial (X.presheaf.stalk x)]

def varyingEquiv {Y : ∀ U : Opens X, (TopCat.of U).Sheaf CommRingCat.{u}}
    (a : ∀ U : Opens X, onRing (ring X) U ≅ ring (subspace (Y U))) :
    FiniteClasses X ≃ Σ ρ : LocallyConstant X ℕ, ∀ r, Classes (subspace (Y (region ρ r))) r :=
  separateRanks.trans (Equiv.sigmaCongrRight fun ρ ↦
    atEquiv (ρ := ρ) (Y := fun r ↦ Y (region ρ r)) (fun r ↦ a (region ρ r)))

def classification :
    FiniteClasses X ≃ Σ ρ : LocallyConstant X ℕ, ∀ r,
      Classes (subspace (restrictedRing (X := X) (region ρ r))) r :=
  varyingEquiv (X := X) (Y := restrictedRing (X := X)) (canonical (X := X))

theorem classification_rank (h : FiniteLocallyFree M) (x : X) :
    (classification (X := X) (ofFinite h)).1 x = Twist.rank h x := rfl

theorem classification_piece (h : FiniteLocallyFree M) (r : ℕ) :
    (classification (X := X) (ofFinite h)).2 r =
      ofModule (rank_of_constant (canonical (level h r)) h (r := r) (fun x ↦ x.property)) :=
  separateAt_eq (ρ := profile (ofFinite h)) (Y := fun i ↦ restrictedRing (level h i))
    (fun i ↦ canonical (level h i)) ⟨ofFinite h,rfl⟩ h rfl r _

end ANNS.ChapterII.Ringed.OpenRank
