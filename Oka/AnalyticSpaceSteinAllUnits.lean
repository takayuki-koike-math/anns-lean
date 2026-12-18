module

public import Oka.AnalyticSpaceSteinFiniteUnits

/-! Universal structural comparisons for any proper map, characterized on the coherent modules pulled back by the finite part of any Stein factorization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SteinChange
variable {X Y P Z : AnalyticSpace} {f : X ⟶ Y} {q : X ⟶ P} {d : P ⟶ Y}
variable (h : IsSteinFactorization f q d)

open BaseChange
include h

theorem universal_mono :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), Mono (BaseChange.comparison f k 0 (functions X))) ↔
    ∀ {M : SheafOfModules.{0} Y.R}, Coherent Y.R M →
      Mono (Ringed.unit q.lift.σ ((BaseChange.pull d).obj M)) := by
  refine ⟨fun a _ m => (split_mono h m).mp (a _ _),fun a => ?_⟩
  apply (universal_mono_tests 0 (properSupport_of_proper h.source_proper _) X.coherent).mpr
  intro D s i
  have p := proper_from_singleton i
  have e := UnitMap.finite_of_injective i p (fun _ _ _ => Subsingleton.elim _ _)
  exact (finite_mono h p e).mpr (a (ProperImage.coherent i p))

theorem universal_epi :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), Epi (BaseChange.comparison f k 0 (functions X))) ↔
    ∀ {M : SheafOfModules.{0} Y.R}, Coherent Y.R M →
      Epi (Ringed.unit q.lift.σ ((BaseChange.pull d).obj M)) := by
  refine ⟨fun a _ m => (split_epi h m).mp (a _ _),fun a => ?_⟩
  apply (universal_epi_tests 0 (properSupport_of_proper h.source_proper _) X.coherent).mpr
  intro D s i
  have p := proper_from_singleton i
  have e := UnitMap.finite_of_injective i p (fun _ _ _ => Subsingleton.elim _ _)
  exact (finite_epi h p e).mpr (a (ProperImage.coherent i p))

theorem universal_iso :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), IsIso (BaseChange.comparison f k 0 (functions X))) ↔
    ∀ {M : SheafOfModules.{0} Y.R}, Coherent Y.R M →
      IsIso (Ringed.unit q.lift.σ ((BaseChange.pull d).obj M)) := by
  refine ⟨fun a _ m => (split_iso h m).mp (a _ _),fun a => ?_⟩
  apply (universal_iso_tests 0 (properSupport_of_proper h.source_proper _) X.coherent).mpr
  intro D s i
  have p := proper_from_singleton i
  have e := UnitMap.finite_of_injective i p (fun _ _ _ => Subsingleton.elim _ _)
  exact (finite_iso h p e).mpr (a (ProperImage.coherent i p))

theorem universal_split :
    CommutesUniversally f (functions X) 0 ↔
      ∀ {M : SheafOfModules.{0} Y.R} (m : Coherent Y.R M),
        IsIso (BaseChange.comparison f (Split.proj m) 0 (functions X)) := by
  refine ⟨fun a _ m => a _ _,fun a => (universal_iso h).mpr ?_⟩
  exact fun {_} m => (split_iso h m).mp (a m)

theorem universal_of_projection (u : SteinProjection.Universal q) :
    CommutesUniversally f (functions X) 0 :=
  (universal_iso h).mpr fun {_} m => u.unit (coherent_pull d m)
end SteinChange
end Oka.Grauert.AnalyticSpace
