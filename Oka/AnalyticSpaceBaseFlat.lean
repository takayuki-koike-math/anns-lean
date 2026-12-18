module

public import Oka.AnalyticSpaceBaseModules
public import Oka.SquareFlatLiftEither

/-! Base change across arbitrary analytic cartesian squares by stalkwise flatness, or by flat coefficients and surjective specialization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {M N : SheafOfModules.{0} X.R}

def FlatAt (k : Z ⟶ Y) (z : Z) : Prop :=
  let _ := (k.stalkMap z).toAlgebra
  Module.Flat (Y.LocalRing (k.base z)) (Z.LocalRing z)

theorem flatAt_iff (k : Z ⟶ Y) (z : Z) : FlatAt k z ↔ BaseFlat k.lift z := Iff.rfl

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem flat_change (l : ∀ z, FlatAt k z) (q : ℕ) : IsIso (change sq q M) :=
  flat_pull f.lift g.lift k.lift (commutes sq.w) X.scalars W.scalars Y.scalars Z.scalars
    X.atlas Y.atlas W.atlas Z.atlas h m (cartesian sq) (fun z => (jets sq z).jets)
    W.coherent l q

theorem mixed (q : ℕ) (l : ∀ z, FlatAt k z ∨
    (FlatAlong f.lift M (k.base z) X.scalars ∧ Good f.lift q (k.base z) X.scalars M)) :
    IsIso (change sq q M) :=
  either_pull f.lift g.lift k.lift (commutes sq.w) X.scalars W.scalars Y.scalars Z.scalars
    X.atlas Y.atlas W.atlas Z.atlas h m (cartesian sq) (fun z => (jets sq z).jets)
    W.coherent Y.coherent Z.coherent q l

theorem base_change (q : ℕ) (l : ∀ z, FlatAlong f.lift M (k.base z) X.scalars)
    (b : ∀ z, Good f.lift q (k.base z) X.scalars M) : IsIso (change sq q M) :=
  mixed sq h m q fun z => Or.inr ⟨l z,b z⟩

theorem of_beta (q : ℕ) (l : ∀ z, FlatAlong f.lift M (k.base z) X.scalars)
    (b : ∀ z, Function.Surjective (FlatFamily.beta f.lift M Y.scalars X.atlas Y.atlas q
      (k.base z))) : IsIso (change sq q M) :=
  base_change sq h m q l fun z => (good_iff f.lift q Y.scalars (k.base z) X.scalars
    X.atlas Y.atlas h m Y.coherent (l z)).mpr (b z)
end BaseChange
end Oka.Grauert.AnalyticSpace
