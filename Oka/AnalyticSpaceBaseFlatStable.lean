module

public import Oka.AnalyticSpaceBaseCanonical
public import Oka.BaseTensorFlat

/-! Analytic flatness at a single point is preserved by every analytic base change. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange TraceTensor


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}

theorem flat_along (f : X ⟶ Y) (p : Y) (x : Fiber f.base p) (l : FlatAt f x.val) :
    let _ := (alongHom f.lift.σ p x).toAlgebra
    Module.Flat (Y.LocalRing p) (X.LocalRing x.val) := by
  obtain ⟨x,e⟩ := x
  change f.base x = p at e
  subst p
  exact l

theorem stable (sq : IsPullback j g f k) (w : W) (l : FlatAt f (j.base w)) :
    FlatAt g w := by
  let z : Fiber g.base (g.base w) := ⟨w,rfl⟩
  let x := BaseSquare.onFibre (commutes sq.w) (g.base w) z
  let _ := (show Y.LocalRing (k.base (g.base w)) →+* X.LocalRing (j.base w) from
    alongHom f.lift.σ (k.base (g.base w)) x).toAlgebra
  let _ := (g.stalkMap w).toAlgebra
  have : Module.Flat (Y.LocalRing (k.base (g.base w))) (X.LocalRing (j.base w)) :=
    flat_along f _ x l
  have : IsLocalHom (algebraMap (Z.LocalRing (g.base w)) (W.LocalRing w)) := g.local w
  apply BaseTensor.flat_of_jets (M := X.LocalRing (j.base w)) (N := W.LocalRing w)
    (ringArrow f.lift g.lift k.lift (commutes sq.w) (g.base w) z) (W.LocalRing w)
  intro n
  rw [← StalkRing.maximal_eq Z.T Z.atlas (g.base w)]
  exact (jets sq (g.base w)).jets z n

theorem stable_left (sq : IsPullback j g f k) (w : W) (l : FlatAt k (g.base w)) :
    FlatAt j w := stable sq.flip w l

theorem flat_pullback (f : X ⟶ Y) (k : Z ⟶ Y) (l : ∀ x, FlatAt f x) (w : (pullback f k).carrier) :
    FlatAt (pullback.snd f k) w :=
  stable (FibreProduct.canonical f k) w (l _)
end BaseChange
end Oka.Grauert.AnalyticSpace
