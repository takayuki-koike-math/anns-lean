module

public import ANNS.ChapterIII.BundleClassification
public import ANNS.ChapterII.GeometricDescentCommon

/-! # ANNS III.2.12. The open restriction of the holomorphic structure sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000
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

namespace Varying

open Locus FunctionRegularity.OpenRestriction

variable {M N : Modules.Mod (space A.functions)} (h : Modules.FiniteLocallyFree M)
    (k : Modules.FiniteLocallyFree N)

theorem compatible (A : Atlas X) (U : Opens X) :
    Compatible (X := TopCat.of X) U A.functions.toFunctionRegularity
      (A.openAtlas U).functions.toFunctionRegularity :=
  fun f x ↦ Atlas.good_open (A := A) (U := U) (w := f) (p := x)
    (v := fun y ↦ f y.val) (fun _ ↦ rfl)

abbrev onOpen (A : Atlas X) (U : Opens X) :
    Modules.Mod (space A.functions) ⥤ Modules.Mod (space (A.openAtlas U).functions) :=
  Locus.restrict (B := A.functions) (C := (A.openAtlas U).functions) (compatible A U)

theorem const_iff (U : Opens X) (r : ℕ) :
    Modules.Rank ((onOpen A U).obj M) r ↔ U ≤ part (B := A.functions) h r :=
  Locus.const_iff (B := A.functions) (C := (A.openAtlas U).functions) (compatible A U) h

end Varying

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
