module

public import ANNS.ChapterII.OpenRankClassification
public import ANNS.ChapterII.GeometricDescentVaryingContinuous
public import ANNS.ChapterII.GeometricDescentVaryingSmooth
public import ANNS.ChapterII.GeometricDescentNativeClassification

/-! # ANNS II.3.103. Classify continuous and smooth bundles when dimension varies between components. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

open OpenRank (FiniteClasses ofFinite region)
open FunctionRegularity.OpenRestriction
attribute [local instance] Locus.nonzero

namespace Continuous

def byRank (S : TopCat.{0}) :
    FiniteClasses (space (Functions.continuous S)) ≃
      Σ ρ : LocallyConstant S ℕ, ∀ r, CousinData.Vector.Classes (TopCat.of (region ρ r)) r :=
  (OpenRank.varyingEquiv (X := space (Functions.continuous S))
    (Y := fun W ↦ (Functions.continuous (TopCat.of W)).sheaf)
    (fun W ↦ Locus.coefficients (B := Functions.continuous S) (C := Functions.continuous (TopCat.of W))
      (continuous_compatible W))).trans
        (Equiv.sigmaCongrRight fun ρ ↦ Equiv.piCongrRight fun r ↦
          bundleEquiv (TopCat.of (region ρ r)) r)

variable {M : Modules.Mod (space (Functions.continuous S))}
    (h : FiniteLocallyFree M)

theorem byRank_number (x : S) : (byRank S (ofFinite h)).1 x = Locus.number h x := rfl

theorem byRank_piece (r : ℕ) :
    (byRank S (ofFinite h)).2 r =
      bundleEquiv (TopCat.of (Locus.part h r)) r (ofModule (onPart h r).rank) := by
  let b := Functions.continuous S
  let ρ := OpenRank.profile (ofFinite h)
  let C := fun s ↦ Functions.continuous (TopCat.of (region ρ s))
  exact congrArg (bundleEquiv (TopCat.of (Locus.part h r)) r)
    (OpenRank.separateAt_eq (ρ := ρ) (Y := fun s ↦ (C s).sheaf)
      (fun s ↦ Locus.coefficients (B := b) (C := C s) (continuous_compatible _))
        ⟨ofFinite h,rfl⟩ h rfl r (onPart h r).rank)

end Continuous

namespace Smooth

def byRank (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : TopCat.{0}) [ChartedSpace H S] :
    FiniteClasses (space (smoothRing H S)) ≃
      Σ ρ : LocallyConstant S ℕ, ∀ r,
        RegularClasses (smooth_local H (TopCat.of (region ρ r))) r :=
  (OpenRank.varyingEquiv (X := space (smoothRing H S))
    (Y := fun W ↦ (smoothRing H (TopCat.of W)).sheaf)
    (fun W ↦ Locus.coefficients (B := smoothRing H S) (C := smoothRing H (TopCat.of W))
      (smooth_compatible W 𝓘(ℝ,H)))).trans
        (Equiv.sigmaCongrRight fun ρ ↦ Equiv.piCongrRight fun r ↦
          classification H (TopCat.of (region ρ r)) r)

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    {M : Modules.Mod (space (smoothRing H S))}
    (h : FiniteLocallyFree M)

theorem byRank_number (x : S) : (byRank H S (ofFinite h)).1 x = Locus.number h x := rfl

theorem byRank_piece (r : ℕ) :
    (byRank H S (ofFinite h)).2 r =
      classification H (TopCat.of (Locus.part h r)) r (ofModule (onPart h r).rank) := by
  let b := smoothRing H S
  let ρ := OpenRank.profile (ofFinite h)
  let C := fun s ↦ smoothRing H (TopCat.of (region ρ s))
  exact congrArg (classification H (TopCat.of (Locus.part h r)) r)
    (OpenRank.separateAt_eq (ρ := ρ) (Y := fun s ↦ (C s).sheaf)
      (fun s ↦ Locus.coefficients (B := b) (C := C s) (smooth_compatible _ 𝓘(ℝ,H)))
        ⟨ofFinite h,rfl⟩ h rfl r (onPart h r).rank)

end Smooth

end ANNS.ChapterII.Ringed.GeometricDescent
