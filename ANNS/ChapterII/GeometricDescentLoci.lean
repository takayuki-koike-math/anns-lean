module

public import ANNS.ChapterII.OpenRankConstant
public import ANNS.ChapterII.OpenRegularSmooth
public import ANNS.ChapterII.GeometricDescentHom

/-! # ANNS II.3.103. The locus of rank r and regular functions on an open subspace. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 52000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

namespace Locus
open FunctionRegularity.OpenRestriction
local instance nonzero (B : Functions S) (x : S) : Nontrivial ((space B).presheaf.stalk x) :=
  let := B.stalk_local x
  inferInstanceAs (Nontrivial (B.presheaf.stalk x))
variable {W : Opens S} {C : Functions (TopCat.of W)}
    {M N : Modules.Mod (space B)} (a : Compatible W B.toFunctionRegularity C.toFunctionRegularity)

abbrev coefficients : SheafModules.CompactMV.Intrinsic.onRing (ring (space B)) W ≅
    ring (space C) := FunctionRegularity.OpenRestriction.iso W B.toFunctionRegularity C.toFunctionRegularity a

abbrev restrict : Modules.Mod (space B) ⥤ Modules.Mod (space C) :=
  OpenRank.restrict (X := space B) (W := W) (G := C.sheaf) (coefficients a)

variable (h : FiniteLocallyFree M)

abbrev number : S → ℕ := Twist.rank h
abbrev part (r : ℕ) : Opens S := level h r

theorem clopen (r : ℕ) : IsClopen (part h r : Set S) :=
  ⟨closed_level h r,(part h r).isOpen⟩

theorem cover : iSup (part h) = ⊤ := level_cover h

theorem disjoint : Pairwise (fun r s ↦ Disjoint (part h r) (part h s)) := level_disjoint h

theorem const_iff : Rank ((restrict a).obj M) r ↔ W ≤ part h r :=
  OpenRank.level_iff (X := space B) (W := W) (G := C.sheaf) (coefficients a) h

def frames (k : W ≤ part h r) : Frames ((restrict a).obj M) r :=
  OpenRank.constantFrames (X := space B) (W := W) (G := C.sheaf) (coefficients a) h (fun x ↦ k x.property)

end Locus

end ANNS.ChapterII.Ringed.GeometricDescent
