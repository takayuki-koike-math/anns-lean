module

public import Oka.ForsterBounded
public import Oka.AnalyticSpaceOpenSectionPull

/-! Restriction to an open part of an analytic space, retaining the entire local ring map even in the presence of nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open RegularSequence AnalyticChart Locality Transfer AnalyticSheaf Stein AnalyticSpace AnalyticSpace.Coordinates SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {V W : Opens (Coordinates.space I)} {U : Opens X}

structure Patch (U : Opens X) (V : Opens (Coordinates.space I)) where
  f : OpenPart.space U ⟶ Coordinates.space I
  into : ∀ x, f.base x ∈ V

namespace Patch

variable (P : Patch U V)

def image (x : U) : V := ⟨P.f.base x,P.into x⟩

def stalk (x : U) : (Coordinates.space I).LocalRing (P.f.base x) →+* X.LocalRing x.val :=
  (StalkRing.fromOpen X.R U x).toRingHom.comp (P.f.stalkMap x)

theorem stalk_id (x : U) (u : (Coordinates.space I).LocalRing (P.f.base x)) :
    (OpenPart.inclusion U).stalkMap x (P.stalk x u) = P.f.stalkMap x u :=
  (StalkRing.fromOpen X.R U x).injective (OpenPart.on_stalk U x _)

theorem scalar (x : U) (z : ℂ) :
    P.stalk x ((Coordinates.space I).scalarAt (P.f.base x) z) = X.scalarAt x.val z := by
  change StalkRing.fromOpen X.R U x (P.f.stalkMap x (StalkRing.global (Coordinates.space I).R (P.f.base x) ((Coordinates.space I).scalars z))) = _
  rw [P.f.scalar,← (OpenPart.inclusion U).scalar x z]
  exact OpenPart.on_stalk U x _

theorem value (x : U) (u : (Coordinates.space I).LocalRing (P.f.base x)) :
    X.residue x.val (P.stalk x u) = (Coordinates.space I).residue (P.f.base x) u := by
  exact ((OpenPart.inclusion U).residue x _).symm.trans
    ((congrArg _ (P.stalk_id x u)).trans (P.f.residue x u))

def res : Coeff (O I).R V →+* Coeff X.R U :=
  let l : U ≤ Stein.Open.up U (pre P.f.base V) :=
    fun x h => (Stein.Open.up_mem U ⟨x,h⟩).mpr (P.into ⟨x,h⟩)
  (ρ X.R l).comp (pull P.f.lift.σ V)

theorem res_germ (s : Coeff (O I).R V) (x : U) :
    StalkRing.germ X.R x.property (P.res s) =
      P.stalk x (StalkRing.germ (O I).R (P.into x) s) := by
  let Q := pre P.f.base V
  let a : Coeff X.R (Stein.Open.up U Q) := pull P.f.lift.σ V s
  let l : U ≤ Stein.Open.up U Q := fun y h =>
    (Stein.Open.up_mem U ⟨y,h⟩).mpr (P.into ⟨y,h⟩)
  exact (StalkRing.restrict X.R l x.property a).trans
    (((congrArg (StalkRing.fromOpen X.R U x) (pullAt_germ P.f.lift x (P.into x) s)).trans
      (StalkRing.fromOpen_germ X.R U x (V := Q) (P.into x) a)).symm)

end Patch
end Oka.Grauert.Forster
