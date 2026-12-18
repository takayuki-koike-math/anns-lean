module

public import Oka.AnalyticSpaceUnitClosed

/-! Joint injectivity on local rings implies that the unit map is monic. In particular this holds for surjective flat maps. -/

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

theorem section_injective (a : ∀ (y : Y) (r s : Y.LocalRing y),
    (∀ (x : X) (e : f.base x = y), f.atPoint x e r = f.atPoint x e s) → r = s)
    (U : Opens Y) : Function.Injective (Transfer.pull f.lift.σ U) := by
  intro v w h
  apply GermFamily.germ_ext
  intro y
  apply a
  intro x e
  rw [at_germ,at_germ]
  refine (pullAt_germ f.lift x (e.symm ▸ y.property) v).trans ?_
  rw [h]
  exact (pullAt_germ f.lift x (e.symm ▸ y.property) w).symm

theorem monic_of_sections (l : ∀ U, Function.Injective (Transfer.pull f.lift.σ U)) :
    Mono (arrow f) := by
  constructor
  intro N a b h
  ext U s
  exact (l U.unop) (a₁ := action a U.unop s) (a₂ := action b U.unop s)
    (congrArg (fun j => action j U.unop s) h)

theorem mono_of_injective (v : Function.Surjective f.base)
    (i : ∀ x, Function.Injective (f.stalkMap x)) : Mono (arrow f) := by
  apply monic_of_sections
  apply section_injective
  intro y
  obtain ⟨x,rfl⟩ := v y
  exact fun _ _ e => i x (e x rfl)

theorem mono_of_flat (v : Function.Surjective f.base) (l : ∀ x, BaseChange.FlatAt f x) :
    Mono (arrow f) := mono_of_injective f v fun x => (l x).injective
end UnitMap
end Oka.Grauert.AnalyticSpace
