module

public import Oka.AnalyticSpaceBaseDetectEpi
public import Oka.AnalyticSpaceSteinBase
public import Oka.FibreStalkLinear
public import Oka.SharpStalk

/-! On a finite fibre, pullback of functions gives exactly the tuple of local homomorphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule _root_.Oka.Grauert.Nullstellensatz


namespace UnitMap
variable {W X Y Z : AnalyticSpace} (f : X ⟶ Y)

abbrev arrow := Evaluated.unitMap f.lift.σ

abbrev component (x : X) :=
  FibreStalk.toFibre f.lift.σ Y.scalars X.scalars (SheafOfModules.unit X.R)
    (RingHom.ext f.constants) (f.base x)

theorem apply_stalk (x : X) (s : Y.LocalRing (f.base x)) :
    component f x
      (morph Y.scalars (f.base x) (arrow f) (unitMap Y.scalars (f.base x) s)) ⟨x,rfl⟩ =
      unitMap X.scalars x (f.stalkMap x s) := by
  obtain ⟨U,_,h,a,rfl⟩ := StalkRing.repr s (show f.base x ∈ (⊤ : Opens Y) from trivial)
  unfold component
  rw [unitMap_germ, morph_germ, FibreStalk.germ_formula, pullAt_germ f.lift x h, unitMap_germ]
  rfl

theorem lift_stalk (e : FiniteOver f.base) (x : X) (s : X.LocalRing x) :
    ∃ t, component f x t ⟨x,rfl⟩ = unitMap X.scalars x s := by
  let a : Fiber f.base (f.base x) := ⟨x,rfl⟩
  let b : G X.scalars (SheafOfModules.unit X.R) a.val := unitMap X.scalars x s
  obtain ⟨t,ht⟩ := FibreStalk.surjective f.lift.σ Y.scalars X.scalars
    (SheafOfModules.unit X.R) (RingHom.ext f.constants) e (f.base x) (Pi.single a b)
  exact ⟨t,by simpa only [Pi.single_eq_same] using (congrFun ht a)⟩

theorem onto_of_stalk_epi (e : FiniteOver f.base) (x : X)
    (l : Function.Surjective (morph Y.scalars (f.base x) (arrow f))) :
    Function.Surjective (f.stalkMap x) := by
  intro s
  obtain ⟨t,ht⟩ := lift_stalk f e x s
  obtain ⟨v,rfl⟩ := l t
  obtain ⟨u,rfl⟩ := (unitMap_bijective Y.scalars (f.base x)).surjective v
  exact ⟨u,(unitMap_bijective X.scalars x).injective ((apply_stalk f x u).symm.trans ht)⟩
end UnitMap
end Oka.Grauert.AnalyticSpace
