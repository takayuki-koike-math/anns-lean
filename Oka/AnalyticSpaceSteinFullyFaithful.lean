module

public import Oka.AnalyticSpaceSteinCoherentUnit
public import Oka.AnalyticSpacePureReflect

/-! Universal Stein projections are exactly proper maps with fully faithful pullback on coherent modules, equivalently surjective proper maps with full pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan


namespace SteinProjection
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y}
variable {M N : SheafOfModules.{0} Y.R} (h : IsProperMap f.base)

open BaseChange

theorem Universal.full (a : Universal f) : FullOnCoherent f := by
  apply (full_iff_split a.projection.proper).mpr
  intro P p
  have := a.unit p
  exact ⟨inv (Ringed.unit f.lift.σ P),IsIso.inv_hom_id _⟩

theorem Universal.faithful (a : Universal f) : FaithfulOnCoherent f :=
  universal_iff_faithful.mp a.epic

theorem Universal.hom_bijective (a : Universal f) (n : Coherent Y.R N) :
    Function.Bijective (fun v : M ⟶ N => (BaseChange.pull f).map v) :=
  ⟨a.epic.pull_injective n,(FullOnCoherent.splits a.full a.projection.proper n).full⟩

def Universal.homEquiv (a : Universal f) (n : Coherent Y.R N) (M : SheafOfModules.{0} Y.R) :
    (M ⟶ N) ≃ ((BaseChange.pull f).obj M ⟶ (BaseChange.pull f).obj N) :=
  Equiv.ofBijective _ (a.hom_bijective n)

theorem Universal.homEquiv_apply (a : Universal f) (n : Coherent Y.R N) (v : M ⟶ N) :
    a.homEquiv n M v = (BaseChange.pull f).map v := rfl

include h

theorem universal_iff_full :
    Universal f ↔ Function.Surjective f.base ∧ FullOnCoherent f :=
  ⟨fun a => ⟨a.projection.onto,a.full⟩, fun ⟨t,b⟩ =>
    (universal_iff_unit h).mpr fun {_} m => (b.splits h m).iso_of_onto t m.1⟩

theorem universal_iff_fully_faithful :
    Universal f ↔ FullOnCoherent f ∧ FaithfulOnCoherent f :=
  ⟨fun a => ⟨a.full,a.faithful⟩,fun ⟨b,c⟩ =>
    (universal_iff_full h).mpr ⟨(universal_iff_faithful.mpr c).onto,b⟩⟩

theorem universal_iff_bijective :
    Universal f ↔ ∀ {M N : SheafOfModules.{0} Y.R}, Coherent Y.R M → Coherent Y.R N →
      Function.Bijective (fun u : M ⟶ N => (BaseChange.pull f).map u) :=
  ⟨fun a _ _ _ n => a.hom_bijective n,fun b => (universal_iff_fully_faithful h).mpr
    ⟨fun {_ _} m n => (b m n).2, fun {_ _} m n => (b m n).1⟩⟩
end SteinProjection
end Oka.Grauert.AnalyticSpace
