module

public import Oka.HyperComposedUnit
public import Oka.HyperPushPasting

/-! Horizontal transitivity of the canonical analytic base change for ordinary pullbacks of bounded-below complexes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 162000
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
open BaseSquare
attribute [local instance] Hyper.direct_left Hyper.direct_comparison back_additive
variable (s : IsPullback j g f k) (w : IsPullback d b g i)
variable {U : CochainComplex.Plus (SheafOfModules.{0} W.R)}
variable {V : CochainComplex.Plus (SheafOfModules.{0} T.R)}

@[reassoc]
theorem hyperChange_paste (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (n : ℤ) :
    hyperChange (w.paste_horiz s) K n ≫ (directCoh b.lift.σ n).map (changedCompose j d K).hom =
      (pullCompose k i (originalGroup f K n)).hom ≫
        (pull i).map (hyperChange s K n) ≫ hyperChange w (changed j K) n := by
  have h := ringedAdjoint_natural (commutes (w.paste_horiz s).w)
    (cochainUnit (d ≫ j).lift.σ K)
    (overComplex j d (cochainUnit j.lift.σ K) (cochainUnit d.lift.σ (changed j K))) n
    (𝟙 K) (changedCompose j d K).hom ((id_comp _).trans (cochainUnit_composition j d K).symm)
  rw [Plus.Q.map_id,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,id_comp,
    adjoint_horizontal s w] at h
  exact h.symm
end Oka.Grauert.AnalyticSpace.Cohomology
