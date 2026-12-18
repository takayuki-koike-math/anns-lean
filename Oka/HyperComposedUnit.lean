module

public import Oka.HyperAnalyticPasting
public import Oka.HyperComplexTransport

/-! The adjoint exchange for two analytic squares and the canonical unit for the composite pullback. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 145000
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

theorem adjoint_horizontal
    (a : K ⟶ (Transfer.direct j.lift.σ).mapCochainComplexPlus.obj U)
    (v : U ⟶ (Transfer.direct d.lift.σ).mapCochainComplexPlus.obj V) (n : ℤ) :
    ringedAdjoint (commutes (w.paste_horiz s).w) (overComplex j d a v) n =
      (pullCompose k i (originalGroup f K n)).hom ≫
        (pull i).map (ringedAdjoint (commutes s.w) a n) ≫
          ringedAdjoint (commutes w.w) v n := by
  unfold ringedAdjoint
  rw [exchange_horizontal s w,BaseChange.adjoint_comp]
  rfl

theorem changedCompose_hom_f (j : W ⟶ X) (d : T ⟶ W)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) (r : ℤ) :
    (changedCompose j d K).hom.hom.f r = (pullCompose j d (K.obj.X r)).hom := by
  change ((CochainComplex.Plus.ι _).map (changedCompose j d K).hom).f r = _
  simp only [changedCompose,Functor.preimageIso,Functor.map_preimage]
  rfl

theorem cochainUnit_composition (j : W ⟶ X) (d : T ⟶ W)
    (K : CochainComplex.Plus (SheafOfModules.{0} X.R)) :
    cochainUnit (d ≫ j).lift.σ K ≫
      (Transfer.direct (d ≫ j).lift.σ).mapCochainComplexPlus.map (changedCompose j d K).hom =
    overComplex j d (cochainUnit j.lift.σ K) (cochainUnit d.lift.σ (changed j K)) := by
  apply ObjectProperty.hom_ext
  ext r : 1
  change Ringed.unit (d ≫ j).lift.σ (K.obj.X r) ≫
      (Transfer.direct (d ≫ j).lift.σ).map ((changedCompose j d K).hom.hom.f r) = _
  rw [changedCompose_hom_f]
  exact pullCompose_unit j d (K.obj.X r)
end Oka.Grauert.AnalyticSpace.Cohomology
