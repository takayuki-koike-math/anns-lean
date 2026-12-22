module

public import Oka.HyperFiniteExchange
public import Oka.AnalyticSpaceImmersionCoefficients
public import Oka.AnalyticSpaceImmersionStable

/-! On stalks over a closed immersion, the restriction of hypercohomology factors through the true base change map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 113000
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
variable (s : IsPullback j g f k)
variable (h : ClosedImmersion k)
variable (N : CochainComplex.Plus (SheafOfModules.{0} X.R))
attribute [local instance] Hyper.direct_left Hyper.direct_comparison

def closedExchange (h : ClosedImmersion k) (z : Z) (n : ℤ) :
    G Y.scalars (originalGroup f (vertical j N) n) (k.base z) ≃ₗ[ℂ]
      G Z.scalars (pushGroup j g N n) z :=
  (FibreStalk.via Y.scalars (k.base z)
    (finiteExchange s N (h.stable s).finite h.finite n)).trans (h.stalkEquiv z _)

theorem closedExchange_apply (z : Z) (n : ℤ)
    (x : G Y.scalars (originalGroup f N n) (k.base z)) :
    closedExchange s N h z n
      (morph Y.scalars (k.base z) ((directCoh f.lift.σ n).map (restrictTerms j N)) x) =
      morph Z.scalars z (hyperChange s N n) (unitLinear k z _ x) := by
  let e := finiteExchange s N (h.stable s).finite h.finite n
  let v := (directCoh f.lift.σ n).map (restrictTerms j N)
  change h.stalkEquiv z _ (morph Y.scalars (k.base z) e.hom (morph _ _ v x)) = _
  rw [← ComplexStalk.comp,h.stalk_apply]
  have t : v ≫ e.hom = ringedExchange (commutes s.w) (restrictTerms j N) n :=
    act_factor (directSquare (commutes s.w)) (restrictTerms j N) n
  rw [t]
  exact (Ringed.adjoint_apply k.lift.σ Y.scalars Z.scalars z
    (ringedExchange (commutes s.w) (restrictTerms j N) n) x).symm
end Oka.Grauert.AnalyticSpace.Cohomology
