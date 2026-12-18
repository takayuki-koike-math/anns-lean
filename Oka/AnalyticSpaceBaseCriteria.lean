module

public import Oka.AnalyticSpaceBaseFlat
public import Oka.ClosedFibreConstant
public import Oka.DegreeGapIsolated

/-! Cohomological criteria for arbitrary analytic base changes, including singular and nonreduced bases. -/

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

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem constant (q : ℕ) (l : ∀ x, FlatOver f.lift M X.scalars x)
    (b : ∀ U, Function.Injective (Y.T.map U))
    (e : ∀ z, ∀ᶠ y in 𝓝 (k.base z), ClosedFibre.h f.lift M Y.scalars X.scalars q y =
      ClosedFibre.h f.lift M Y.scalars X.scalars q (k.base z)) :
    IsIso (change sq q M) :=
  base_change sq h m q (fun _ x _ => l x) (fun z =>
    ((ClosedFibre.adjacent f.lift Y.scalars X.scalars X.atlas Y.atlas h m
      (RingHom.ext (reduce_constant Y)) l Y.coherent b q (k.base z)).mp (e z)).1)

theorem gap (q : ℕ) (l : ∀ z, FlatAlong f.lift M (k.base z) X.scalars)
    (p : ∀ z, DegreeGap.Vanishes f.lift X.scalars (k.base z) q M ∨
      DegreeGap.Vanishes f.lift X.scalars (k.base z) (q+1) M) :
    IsIso (change sq q M) :=
  base_change sq h m q l (fun z => (p z).elim
    (DegreeGap.good f.lift X.scalars (k.base z) q)
    (DegreeGap.previous f.lift Y.scalars X.scalars X.atlas Y.atlas h m Y.coherent
      (k.base z) (l z) q))

theorem separated (l : ∀ z, FlatAlong f.lift M (k.base z) X.scalars)
    (p : ∀ z, DegreeGap.Separated f.lift X.scalars (k.base z) M) (q : ℕ) :
    IsIso (change sq q M) :=
  gap sq h m q l fun z => p z q

theorem vanishes (q : ℕ) (l : ∀ z, FlatAlong f.lift M (k.base z) X.scalars)
    (e : ∀ z, Subsingleton (ClosedFibre.H f.lift M Y.scalars X.scalars q (k.base z))) :
    IsIso (change sq q M) :=
  base_change sq h m q l fun z =>
    ((ClosedFibre.vanishing f.lift Y.scalars X.scalars X.atlas Y.atlas h m
      (RingHom.ext (reduce_constant Y)) Y.coherent q (k.base z) (l z)).mp (e z)).2
end BaseChange
end Oka.Grauert.AnalyticSpace
