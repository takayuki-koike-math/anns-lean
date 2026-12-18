module

public import Oka.AnalyticSpaceUnitStalk

/-! Over a point with just one preimage, injectivity and surjectivity on the unit module agree with the corresponding local-ring tests. -/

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
variable (e : FiniteOver f.base) (i : Function.Injective f.base)

include e i
theorem component_injective (x : X) :
    Function.Injective (fun t => component f x t ⟨x,rfl⟩) := by
  intro v w h
  apply FibreStalk.injective f.lift.σ Y.scalars X.scalars _ (RingHom.ext f.constants) e (f.base x)
  funext z
  obtain rfl : z = ⟨x,rfl⟩ := Subtype.ext (i z.property)
  exact h

theorem unit_onto (x : X) :
    Function.Surjective (morph Y.scalars (f.base x) (arrow f)) ↔
      Function.Surjective (f.stalkMap x) := by
  refine ⟨onto_of_stalk_epi f e x,fun a t => ?_⟩
  obtain ⟨s,hs⟩ := (unitMap_bijective X.scalars x).surjective (component f x t ⟨x,rfl⟩)
  obtain ⟨r,rfl⟩ := a s
  exact ⟨unitMap Y.scalars _ r,component_injective f e i x ((apply_stalk f x r).trans hs)⟩

theorem unit_injective (x : X) :
    Function.Injective (morph Y.scalars (f.base x) (arrow f)) ↔
      Function.Injective (f.stalkMap x) := by
  constructor
  · intro a s t l
    apply (unitMap_bijective Y.scalars (f.base x)).injective
    apply a
    apply component_injective f e i x
    exact (apply_stalk f x s).trans ((congrArg (unitMap X.scalars x) l).trans
      (apply_stalk f x t).symm)
  intro a s t l
  obtain ⟨s,rfl⟩ := (unitMap_bijective Y.scalars (f.base x)).surjective s
  obtain ⟨t,rfl⟩ := (unitMap_bijective Y.scalars (f.base x)).surjective t
  exact congrArg (unitMap Y.scalars (f.base x)) (a ((unitMap_bijective X.scalars x).injective
    ((apply_stalk f x s).symm.trans (l ▸ apply_stalk f x t))))
end UnitMap
end Oka.Grauert.AnalyticSpace
