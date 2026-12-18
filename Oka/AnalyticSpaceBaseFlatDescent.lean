module

public import Oka.AnalyticSpaceBaseFlatStable
public import Oka.FaithfulFlatDescent

/-! Composition, faithful flatness on local rings, and descent of flatness in an analytic cartesian square. -/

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

theorem flat_iff (f : X ⟶ Y) (x : X) : FlatAt f x ↔ (f.stalkMap x).Flat :=
  Iff.rfl

theorem FlatAt.faithful {x : X} (l : FlatAt f x) : (f.stalkMap x).FaithfullyFlat := by
  let _ := (f.stalkMap x).toAlgebra
  have : IsLocalHom (algebraMap (Y.LocalRing (f.base x)) (X.LocalRing x)) := f.local x
  have : Module.Flat (Y.LocalRing (f.base x)) (X.LocalRing x) := l
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

theorem FlatAt.injective {x : X} (l : FlatAt f x) : Function.Injective (f.stalkMap x) :=
  l.faithful.injective

theorem FlatAt.comp {w : W} (p : FlatAt j w) (q : FlatAt f (j.base w)) :
    FlatAt (j ≫ f) w := by
  rw [flat_iff,show (j ≫ f).stalkMap w =
    (j.stalkMap w).comp (f.stalkMap (j.base w)) from RingHom.ext (comp_stalk _ _ w)]
  exact RingHom.Flat.comp q p

theorem FlatAt.comp_iff {w : W} (p : FlatAt j w) (f : X ⟶ Y) :
    FlatAt (j ≫ f) w ↔ FlatAt f (j.base w) := by
  rw [flat_iff,show (j ≫ f).stalkMap w =
    (j.stalkMap w).comp (f.stalkMap (j.base w)) from RingHom.ext (comp_stalk _ _ w)]
  exact FaithfulDescent.comp_iff p.faithful

theorem flat_iff_of_flat_base (sq : IsPullback j g f k) (w : W) (l : FlatAt k (g.base w)) :
    FlatAt g w ↔ FlatAt f (j.base w) := by
  refine ⟨fun h => ?_,stable sq w⟩
  rw [← (stable_left sq w l).comp_iff f,sq.w]
  exact h.comp l

theorem descent (sq : IsPullback j g f k) (l : ∀ z, FlatAt k z)
    (e : Function.Surjective k.base) :
    (∀ w, FlatAt g w) ↔ ∀ x, FlatAt f x := by
  refine ⟨?_,fun h w => stable sq w (h _)⟩
  intro h x
  obtain ⟨z,t⟩ := e (f.base x)
  obtain ⟨w,rfl,_⟩ := pair sq x z t.symm
  exact (flat_iff_of_flat_base sq w (l _)).mp (h w)
end BaseChange
end Oka.Grauert.AnalyticSpace
