module

public import Oka.AnalyticSpacePureGlobals
public import Oka.SharpMultiplier

/-! A map is universally epic precisely when pullback is faithful on coherent modules. It suffices to test maps from the unit to coherent modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R}
variable {U V : Opens Y}
variable {f : X ⟶ Y} (a : UniversallyEpic f)

open _root_.Oka.Grauert.Nullstellensatz

theorem times_natural {P : SheafOfModules.{0} Y.R} (v : M ⟶ P) (s : Sec M ⊤) :
    times s ≫ v = times (action v ⊤ s) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  let a : Coeff Y.R U.unop := t
  change action v U.unop (a • rst M le_top s) = a • rst P le_top (action v ⊤ s)
  rw [map_smul,action_res]

theorem times_injective : Function.Injective (times (M := M)) := by
  intro s t e
  have h := congrArg (fun a => action a ⊤ (1 : Coeff Y.R ⊤)) e
  exact (one_smul (Coeff Y.R ⊤) s).symm.trans ((times_global s 1).symm.trans
    (h.trans ((times_global t 1).trans (one_smul (Coeff Y.R ⊤) t))))

def FaithfulOnCoherent (f : X ⟶ Y) : Prop :=
  ∀ {M N : SheafOfModules.{0} Y.R}, Coherent Y.R M → Coherent Y.R N →
    Function.Injective (fun u : M ⟶ N => (pull f).map u)

theorem UniversallyEpic.pull_injective (a : UniversallyEpic f) (m : Coherent Y.R M)
    {P : SheafOfModules.{0} Y.R} : Function.Injective (fun u : P ⟶ M => (pull f).map u) := by
  have := a.pure m
  intro v w e
  apply (cancel_mono (Ringed.unit f.lift.σ M)).mp
  rw [← Ringed.unit_natural,← Ringed.unit_natural]
  exact congrArg (fun u => Ringed.unit f.lift.σ P ≫ (direct f.lift.σ).map u) e

theorem universal_of_unit_tests
    (h : ∀ {M : SheafOfModules.{0} Y.R}, Coherent Y.R M →
      Function.Injective (fun u : SheafOfModules.unit Y.R ⟶ M => (pull f).map u)) :
    UniversallyEpic f := by
  apply DetectsSections.universal
  intro M m s t e
  apply times_injective
  apply h m
  apply Ringed.unique f.lift.σ
  rw [Ringed.unit_natural,Ringed.unit_natural,times_natural,times_natural,e]

theorem universal_iff_faithful : UniversallyEpic f ↔ FaithfulOnCoherent f :=
  ⟨fun b _ _ _ n => b.pull_injective n,
    fun l => universal_of_unit_tests fun {_} m => l Y.coherent m⟩
end BaseChange
end Oka.Grauert.AnalyticSpace
