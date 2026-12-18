module

public import Oka.GenericCohomologyFamilies
public import Oka.AnalyticFiltrationRegular

/-! Simultaneous Grauert strata with regular local rings and prescribed constructible data. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Generic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing StalkModule RegularSequence RelativeFlatness ComplexStalk BaseChange AnalyticFiltration Constructible
open scoped ENat
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y} {M N : SheafOfModules.{0} X.R}
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {y : Y} {q n r : ℕ}
variable {E F : Set Y} {U : Opens Y}
variable {T D : AnalyticSpace} {z : Z} {d : T ⟶ W} {a : T ⟶ X} {b : T ⟶ Z}
attribute [local instance] StalkModule.structureAt
variable {ι α : Type} [Finite ι] {H : Y → α} {L : ι → SheafOfModules.{0} X.R}

theorem smooth_layers (h : ∀ j, ProperSupport f.base (L j))
    (m : ∀ j, Coherent X.R (L j)) (v : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ n, Stratum Y (P.level n) (P.layer n)),
      P.Adapted H ∧ (∀ n, (A n).Regular) ∧ ∀ n, ∀ j, ∀ z, OnBase f (L j) (A n).map z := by
  obtain ⟨P,A,b,t,k⟩ := (general_family h m).smooth_adapt v
  exact ⟨P,A,b,t,fun n j => OnBase.restrict (h j) (m j) (OpenPart.inclusion (A n).domain)
    (fun z => k n _ z.property j)⟩

theorem smooth_stratification (h : ProperSupport f.base M) (m : Coherent X.R M) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ n, Stratum Y (P.level n) (P.layer n)),
      P.Adapted (numbers f M) ∧ (∀ n, (A n).Regular) ∧ ∀ n, ∀ z, OnBase f M (A n).map z := by
  obtain ⟨P,A,b,t,k⟩ := (general_on_closed h m).smooth_adapt (stratified h m)
  exact ⟨P,A,b,t,fun n => OnBase.restrict h m (OpenPart.inclusion (A n).domain)
    (fun z => k n _ z.property)⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
