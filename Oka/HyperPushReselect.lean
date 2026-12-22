module

public import Oka.HyperPushPasting
public import Oka.HyperFlatBaseChange
public import Oka.AnalyticSpacePasteIdentity

/-! A natural comparison between two choices of the same Cartesian square, invertible under termwise properness and coherence alone. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 85000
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
variable (s : IsPullback j g f k) {c : T ⟶ Z} (w : IsPullback d c g (𝟙 Z)) (v : d ≫ j = a)

def pushIdentity (j : W ⟶ X) (n : ℤ) : pushFunctor j g n ⟶ pushFunctor (d ≫ j) c n :=
  Functor.whiskerLeft (pushFunctor j g n) (pullIdentity Z).inv ≫ pushComparison j w n

theorem pushIdentity_iso (n : ℤ) [IsIso (hyperChange w (changed j K) n)] :
    IsIso ((pushIdentity w j n).app K) := by
  let _ := pushComparison_iso (K := K) j w n
  simp only [pushIdentity,NatTrans.comp_app,Functor.whiskerLeft_app]
  infer_instance

def transportPush (n : ℤ) : pushFunctor j g n ⟶ pushFunctor a c n :=
  pushIdentity w j n ≫ eqToHom (congrArg (fun x => pushFunctor x c n) v)

theorem transportPush_iso (n : ℤ) [IsIso (hyperChange w (changed j K) n)] :
    IsIso ((transportPush w v n).app K) := by
  subst a
  simp only [transportPush,eqToHom_refl,comp_id]
  exact pushIdentity_iso w n

theorem flat_transportPush (p : ∀ r, ProperSupport f.base (K.obj.X r))
    (l : ∀ r, Coherent X.R (K.obj.X r)) (n : ℤ)
    (s : IsPullback j g f k) :
    IsIso ((transportPush w v n).app K) := by
  let _ := flat_hyperChange w (changed j K) (fun r => proper_module s (p r))
    (fun r => coherent_pull j (l r)) (open_flat (OpenImmersion.identity Z)) n
  exact transportPush_iso w v n
end Oka.Grauert.AnalyticSpace.Cohomology
