module

public import ANNS.ChapterII.GeometricDescentLoci

/-! # ANNS II.3.103. Recover a continuous or smooth bundle on each clopen constant-rank subspace. -/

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

open CousinData.Vector (Model)
open Locus (part)
namespace Continuous
variable {M N : Modules.Mod (space (Functions.continuous S))}
    (h : FiniteLocallyFree M) (r : ℕ)

abbrev onOpen (W : Opens S) :
    Modules.Mod (space (Functions.continuous S)) ⥤
      Modules.Mod (space (Functions.continuous (TopCat.of W))) :=
  Locus.restrict (B := Functions.continuous S) (C := Functions.continuous (TopCat.of W))
    (FunctionRegularity.OpenRestriction.continuous_compatible W)

def onPart : Frames ((onOpen (part h r)).obj M) r :=
  Locus.frames (C := Functions.continuous (TopCat.of (part h r)))
    (FunctionRegularity.OpenRestriction.continuous_compatible (part h r)) h le_rfl

def sectionIso : (onOpen (part h r)).obj M ≅
    (continuousSections (Model r) (Fiber (onPart h r).transition)).sheaf :=
  iso (onPart h r)

end Continuous

namespace Smooth
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    {M N : Modules.Mod (space (smoothRing H S))} (h : FiniteLocallyFree M) (r : ℕ)

abbrev onOpen (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    (W : Opens S) :
    Modules.Mod (space (smoothRing H S)) ⥤
      Modules.Mod (space (smoothRing H (TopCat.of W))) :=
  Locus.restrict (B := smoothRing H S) (C := smoothRing H (TopCat.of W))
    (FunctionRegularity.OpenRestriction.smooth_compatible W 𝓘(ℝ,H))

def onPart : Frames ((onOpen H (part h r)).obj M) r :=
  Locus.frames (C := smoothRing H (TopCat.of (part h r)))
    (FunctionRegularity.OpenRestriction.smooth_compatible (part h r) 𝓘(ℝ,H)) h le_rfl

def sectionIso : (onOpen H (part h r)).obj M ≅
    (regular (S := TopCat.of (part h r)) (H := H) (onPart h r).transition).sheaf :=
  iso (onPart h r)

end Smooth

end ANNS.ChapterII.Ringed.GeometricDescent
