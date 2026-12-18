module

public import Oka.HyperComplexTransport
public import Oka.HyperAnalyticChange

/-! The iterated comparison from a pulled direct image on an intermediate base to the single ordinary pullback of the coefficient complex. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 182000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
open Hyper.Exchange Tensor ComplexStalk StalkModule Hyper.Terms DerivedCategory
attribute [local instance] StalkModule.structureAt
variable (f : X ⟶ Y)
variable (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable {f K}
variable (t : ProperTerms f K.obj)
open scoped Topology
open RelativeFlatness
variable {y : Y}
variable {d : T ⟶ W} {z : Z}
attribute [local instance] DerivedSections.additive
open CategoryTheory.Category
variable (j g) (d : T ⟶ W) (b : T ⟶ D)

def changedComposeIso :
    (pull (d ≫ j)).mapCochainComplexPlus ≅
      (pull j).mapCochainComplexPlus ⋙ (pull d).mapCochainComplexPlus :=
  NatIso.ofComponents (changedCompose j d) (by
    intro K L u
    apply (CochainComplex.Plus.ι _).map_injective
    rw [Functor.map_comp,Functor.map_comp]
    simp only [changedCompose,Functor.preimageIso,Functor.map_preimage]
    ext r : 1
    exact pullCompose_natural (f := j) d (u.hom.f r))

abbrev pushFunctor (n : ℤ) :=
  (pull j).mapCochainComplexPlus ⋙ directCoh g.lift.σ n

def pushPastingIso (n : ℤ) :
    pushFunctor (d ≫ j) b n ≅
      (pull j).mapCochainComplexPlus ⋙ pushFunctor d b n :=
  Functor.isoWhiskerRight (changedComposeIso j d) (directCoh b.lift.σ n)

variable {d b g}

def pushComparison (w : IsPullback d b g i) (n : ℤ) :
    pushFunctor j g n ⋙ pull i ⟶ pushFunctor (d ≫ j) b n :=
  Functor.whiskerLeft (pull j).mapCochainComplexPlus (hyperChangeFunctor w n) ≫
    (pushPastingIso j d b n).inv

theorem pushComparison_app (w : IsPullback d b g i) (n : ℤ) :
    (pushComparison j w n).app K = hyperChange w (changed j K) n ≫
      (directCoh b.lift.σ n).map (changedCompose j d K).inv := rfl

theorem pushComparison_iso (w : IsPullback d b g i) (n : ℤ)
    [IsIso (hyperChange w (changed j K) n)] : IsIso ((pushComparison j w n).app K) := by
  rw [pushComparison_app]
  infer_instance
end Oka.Grauert.AnalyticSpace.Cohomology
