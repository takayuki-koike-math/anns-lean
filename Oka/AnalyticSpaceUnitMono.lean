module

public import Oka.AnalyticSpaceUnitSingle
public import Oka.AnalyticSpaceBaseFinite
public import Oka.AnalyticSpaceBaseStructureArrow
public import Oka.AnalyticSpaceSteinCompose

/-! An analytic monomorphism injects points. If proper, it induces surjections on local rings and hence is a closed immersion. -/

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

theorem injective [Mono f] : Function.Injective f.base := by
  intro x y h
  have e : pointIn x ≫ f = pointIn y ≫ f := by
    refine (point_unique _).trans (Eq.trans ?_ (point_unique _).symm)
    exact congrArg pointIn h
  exact base_apply ((cancel_mono f).mp e) star

theorem finite_of_injective (h : IsProperMap f.base) (e : Function.Injective f.base) :
    FiniteOver f.base where
  finite _ := Set.Subsingleton.finite fun _ s _ t => e (s.trans t.symm)
  closed _ _ := Evaluated.shrink h.isClosedMap

theorem point_square [Mono f] (x : X) :
    IsPullback (pointIn x) (𝟙 pt) f (pointIn x ≫ f) := by
  have w : pointIn x ≫ f = 𝟙 pt ≫ pointIn x ≫ f := (Category.id_comp _).symm
  exact ⟨⟨w⟩,⟨PullbackCone.IsLimit.mk w (fun s => s.snd)
    (fun s => (cancel_mono f).mp ((Category.assoc _ _ _).trans s.condition.symm))
    (fun _ => Category.comp_id _)
    (fun _ _ _ e => (Category.comp_id _).symm.trans e)⟩⟩

theorem point_epi [Mono f] (h : IsProperMap f.base) (x : X) :
    Epi ((BaseChange.pull (pointIn x ≫ f)).map (arrow f)) := by
  let s := point_square f x
  have a := BaseChange.finite_ordinary s (SheafOfModules.unit X.R) h
    (finite_of_injective f h (injective f)) X.coherent
  have b : IsIso (BaseChange.structureArrow s) := by
    rw [BaseChange.structure_eq]
    infer_instance
  have c := Evaluated.unit_iso (SteinProjection.identity pt).structure_iso
  have e := BaseChange.structure_square s
  unfold arrow
  rw [← epi_comp_iff_of_isIso _ (BaseChange.structureArrow s),e]
  infer_instance

theorem closed [Mono f] (h : IsProperMap f.base) : ClosedImmersion f where
  closed := Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨f.base.hom.continuous,injective f,h.isClosedMap⟩
  onto x := onto_of_stalk_epi f (finite_of_injective f h (injective f)) x
    (BaseChange.onto_of_point (arrow f) (pointIn x ≫ f) star (ProperImage.coherent f h).1
      (point_epi f h x))
end UnitMap
end Oka.Grauert.AnalyticSpace
