module

public import Oka.AnalyticSpaceUnitMono
public import Oka.AnalyticSpaceBaseFlatEpi

/-! Closed immersions are precisely proper monomorphisms. For injective proper maps they are detected on the unit module. -/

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

theorem immersion_iff : ClosedImmersion f ↔ IsProperMap f.base ∧ Mono f :=
  ⟨fun h => ⟨h.proper,h.mono⟩,fun ⟨p,_⟩ => closed f p⟩

theorem epi_of_immersion (h : ClosedImmersion f) : Epi (arrow f) := by
  let e := finite_of_injective f h.proper h.closed.injective
  apply (FormalLifts.stalk_epi Y.scalars _).mpr
  intro y
  by_cases t : ∃ x, f.base x = y
  · obtain ⟨x,rfl⟩ := t
    exact (unit_onto f e h.closed.injective x).mpr (h.onto x)
  intro s
  refine ⟨0,?_⟩
  apply FibreStalk.injective f.lift.σ Y.scalars X.scalars _ (RingHom.ext f.constants) e y
  exact funext fun z => (t ⟨z.val,z.property⟩).elim

theorem epi_iff_immersion (h : IsProperMap f.base) (i : Function.Injective f.base) :
    Epi (arrow f) ↔ ClosedImmersion f := by
  refine ⟨fun a => ?_,epi_of_immersion f⟩
  exact ⟨Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨f.base.hom.continuous,i,h.isClosedMap⟩,fun x =>
      onto_of_stalk_epi f (finite_of_injective f h i) x (ComplexStalk.onto _ _ _)⟩

theorem epi_iff_mono (h : IsProperMap f.base) (i : Function.Injective f.base) :
    Epi (arrow f) ↔ Mono f :=
  (epi_iff_immersion f h i).trans ⟨ClosedImmersion.mono,fun _ => closed f h⟩

theorem epi_of_mono (h : IsProperMap f.base) (v : Function.Bijective f.base)
    [a : Mono (arrow f)] : Epi f :=
  BaseChange.epi_of_injective v.2 fun x =>
    (unit_injective f (finite_of_injective f h v.1) v.1 x).mp
      (ComplexStalk.injective _ _ _)
end UnitMap
end Oka.Grauert.AnalyticSpace
