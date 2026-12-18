module

public import Oka.AnalyticSpacePureFaithful
public import Oka.AnalyticSpaceSplitStein

/-! Fullness of coherent pullback and split surjectivity of its adjunction unit for proper maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace BaseChange
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y}
variable {M N : SheafOfModules.{0} Y.R} (h : IsProperMap f.base)

def FullOnCoherent (f : X ⟶ Y) : Prop :=
  ∀ {M N : SheafOfModules.{0} Y.R}, Coherent Y.R M → Coherent Y.R N →
    Function.Surjective (fun u : M ⟶ N => (pull f).map u)

def UnitSplits (f : X ⟶ Y) (M : SheafOfModules.{0} Y.R) : Prop :=
  ∃ r : push f.lift.σ ((pull f).obj M) ⟶ M, r ≫ Ringed.unit f.lift.σ M = 𝟙 _

theorem UnitSplits.full (t : UnitSplits f M) {P : SheafOfModules.{0} Y.R} :
    Function.Surjective (fun u : P ⟶ M => (pull f).map u) := by
  obtain ⟨r,e⟩ := t
  intro w
  refine ⟨Ringed.unit f.lift.σ P ≫ (direct f.lift.σ).map w ≫ r,?_⟩
  apply Ringed.unique f.lift.σ
  rw [Ringed.unit_natural,Category.assoc,Category.assoc,e,Category.comp_id]

theorem FullOnCoherent.splits (a : FullOnCoherent f) (h : IsProperMap f.base)
    (m : Coherent Y.R M) : UnitSplits f M := by
  let N := (pull f).obj M
  let P := push f.lift.σ N
  have c : Coherent Y.R P := Split.direct_coherent (coherent_pull f m) f h
  obtain ⟨r,e⟩ := a c m (Ringed.adjoint f.lift.σ (𝟙 P))
  change (pull f).map r = _ at e
  refine ⟨r,?_⟩
  rw [← Ringed.unit_natural]
  exact (congrArg (fun b => Ringed.unit f.lift.σ P ≫ (direct f.lift.σ).map b) e).trans
    (Ringed.triangle f.lift.σ (𝟙 P))

theorem full_iff_split (h : IsProperMap f.base) :
    FullOnCoherent f ↔ ∀ {M : SheafOfModules.{0} Y.R}, Coherent Y.R M → UnitSplits f M :=
  ⟨fun a _ m => a.splits h m,fun b _ _ _ m => (b m).full⟩
end BaseChange
end Oka.Grauert.AnalyticSpace
