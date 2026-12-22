module

public import Oka.HyperPastedChange

/-! Factorization of the transformation for a pasted square through the push comparison. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 136000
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
variable (p : ∀ r, ProperSupport f.base (K.obj.X r)) (l : ∀ r, Coherent X.R (K.obj.X r))
variable {m n : ℤ}
variable (s : IsPullback j g f k) (w : IsPullback d b g i)

@[reassoc]
theorem hyperChange_factor (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) :
    hyperChange (w.paste_horiz s) K n =
      (pullCompose k i (originalGroup f K n)).hom ≫
        (pull i).map (hyperChange s K n) ≫ (pushComparison j w n).app K := by
  rw [pushComparison_app,← assoc _ (hyperChange w _ _),← assoc,
    ← hyperChange_paste s w,assoc,← Functor.map_comp,
    Iso.hom_inv_id,CategoryTheory.Functor.map_id]
  exact (comp_id _).symm

def originalPastingIso (f : X ⟶ Y) (k : Z ⟶ Y) (i : D ⟶ Z) (n : ℤ) :
    directCoh f.lift.σ n ⋙ pull (i ≫ k) ≅ (directCoh f.lift.σ n ⋙ pull k) ⋙ pull i :=
  NatIso.ofComponents (fun K => pullCompose k i (originalGroup f K n)) (by
    intro K L u
    exact pullCompose_natural (f := k) i ((directCoh f.lift.σ n).map u))

theorem hyperChangeFunctor_paste (n : ℤ) :
    hyperChangeFunctor (w.paste_horiz s) n =
      (originalPastingIso f k i n).hom ≫
        Functor.whiskerRight (hyperChangeFunctor s n) (pull i) ≫ pushComparison j w n := by
  apply NatTrans.ext
  funext K
  exact hyperChange_factor s w K n
end Oka.Grauert.AnalyticSpace.Cohomology
