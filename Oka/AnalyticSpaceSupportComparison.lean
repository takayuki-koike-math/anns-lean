module

public import Oka.AnalyticSpaceSupportPull
public import Oka.AnalyticSpaceClosedTransition

/-! Analytic supports before and after arbitrary pullback differ by a nilpotent closed immersion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange StalkModule ComplexStalk
variable {W X Y Z : AnalyticSpace}
variable {M : SheafOfModules.{0} X.R}

theorem equations_le (j : W ⟶ X) (M : SheafOfModules.{0} X.R) (w : W) :
    Ideal.map (j.stalkMap w) (equations M (j.base w)) ≤
      equations ((BaseChange.pull j).obj M) w := by
  let _ := (j.stalkMap w).toAlgebra
  let _ := structureAt X.scalars M (j.base w)
  let _ := structureAt W.scalars ((BaseChange.pull j).obj M) w
  let e := Ringed.stalkEquiv j.lift.σ X.scalars W.scalars w M W.T X.T
  intro a h
  apply Module.mem_annihilator.mpr
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [← map_smul,Module.mem_annihilator.mp (AnnihilatorBase.lower (X.LocalRing (j.base w))
    (W.LocalRing w) (G X.scalars M (j.base w)) h) y,map_zero]

variable (j : W ⟶ X) (m : Coherent X.R M)

theorem annihilator_le :
    ((annihilator m).inverse j).ideal ≤ (annihilator (BaseChange.coherent_pull j m)).ideal :=
  equations_le j M

def supportComparison :
    (annihilator (BaseChange.coherent_pull j m)).space ⟶ ((annihilator m).inverse j).space :=
  ClosedIdeal.transition (annihilator_le j m)

theorem support_closed_immersion : ClosedImmersion (supportComparison j m) :=
  ClosedIdeal.immersion_transition _

theorem support_nil (z : (annihilator (BaseChange.coherent_pull j m)).space) :
    ∃ n : ℕ, ∀ᶠ w in 𝓝 z, (RingHom.ker ((supportComparison j m).stalkMap w)) ^ n = ⊥ :=
  ClosedIdeal.transition_nil _ (annihilator_pull_locus j m) z

theorem support_iso (l : ∀ w, BaseChange.FlatAt j w) : IsIso (supportComparison j m) :=
  (ClosedIdeal.transition_iso_iff _).mpr (annihilator_pull j m l).symm
end Oka.Grauert.AnalyticSpace
