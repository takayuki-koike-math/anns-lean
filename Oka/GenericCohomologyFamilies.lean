module

public import Oka.GenericCohomologyLayers

/-! One analytic filtration for finitely many coefficients and a prescribed constructible invariant. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Generic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 161000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing StalkModule RegularSequence RelativeFlatness ComplexStalk BaseChange AnalyticFiltration Constructible
open scoped ENat
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y} {M N : SheafOfModules.{0} X.R}
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {y : Y} {q n r : ℕ}
variable {E F : Set Y} {U : Opens Y}
variable {T D : AnalyticSpace} {z : Z} {d : T ⟶ W} {a : T ⟶ X} {b : T ⟶ Z}
attribute [local instance] StalkModule.structureAt
variable {ι α : Type} [Finite ι] {H : Y → α} {L : ι → SheafOfModules.{0} X.R}

theorem general_family (h : ∀ j, ProperSupport f.base (L j)) (m : ∀ j, Coherent X.R (L j)) :
    General Y (fun _ i z => ∀ j, OnBase f (L j) i z) :=
  General.all (G := fun j _ i z => OnBase f (L j) i z)
    (fun j => general_on_closed (h j) (m j))

theorem simultaneous_layers (h : ∀ j, ProperSupport f.base (L j))
    (m : ∀ j, Coherent X.R (L j)) (v : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ n, Stratum Y (P.level n) (P.layer n)),
      P.Adapted H ∧ ∀ n, ∀ j, ∀ z, OnBase f (L j) (A n).map z := by
  obtain ⟨P,A,b,k⟩ := (general_family h m).adapt v
  exact ⟨P,A,b,fun n j => OnBase.restrict (h j) (m j) (OpenPart.inclusion (A n).domain)
    (fun z => k n _ z.property j)⟩

theorem adapted_layers (h : ProperSupport f.base M)
    (m : Coherent X.R M) (v : Stratified Y H) :
    ∃ (P : AnalyticFiltration Y) (A : ∀ n, Stratum Y (P.level n) (P.layer n)),
      P.Adapted H ∧ ∀ n, ∀ z, OnBase f M (A n).map z := by
  obtain ⟨P,A,b,k⟩ := (general_on_closed h m).adapt v
  exact ⟨P,A,b,fun n => OnBase.restrict h m (OpenPart.inclusion (A n).domain)
    (fun z => k n _ z.property)⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
