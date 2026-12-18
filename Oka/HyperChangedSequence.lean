module

public import Oka.HyperTermSecond
public import Oka.HyperTermGrauert
public import Oka.CohomologyRowHomology

/-! The spectral sequence for direct image of an ordinary termwise pullback of a complex on an analytic space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 164000
open AnalyticSpace BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap Row
open scoped ENat
attribute [local instance] Projection.pull_additive Projection.image_additive
attribute [local instance] HasDerivedCategory.standard
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {K L : CochainComplex.Plus (SheafOfModules.{0} X.R)}
variable (j : W ⟶ X) (g : W ⟶ Z) (K : CochainComplex.Plus (SheafOfModules.{0} X.R))
variable (l : ℤ)

abbrev changed := (pull j).mapCochainComplexPlus.obj K

theorem changed_ge [K.obj.IsStrictlyGE l] : (changed j K).obj.IsStrictlyGE l := by
  change CochainComplex.IsStrictlyGE (((pull j).mapHomologicalComplex (.up ℤ)).obj K.obj) l
  infer_instance

abbrev afterChange : E₂CohomologicalSpectralSequence (SheafOfModules.{0} Z.R) :=
  Terms.sequence (Transfer.direct g.lift.σ) (changed j K) l

abbrev pushGroup (n : ℤ) :=
  (derivedH (Transfer.direct g.lift.σ) n).obj (DerivedCategory.Plus.Q.obj (changed j K))

def afterLimit [K.obj.IsStrictlyGE l] (n : ℤ) :
    Convergence (afterChange j g K l) 0 n (pushGroup j g K (n+l)) :=
  let _ := changed_ge j K l
  Terms.convergence _ _ _ n

def afterSecond (p : ℤ) (q : ℕ) :
    ((afterChange j g K l).page 2).X (p,q) ≅
      (Row.direct j g K.obj q).homology (p+l) :=
  Terms.rowHomology (Transfer.direct g.lift.σ) (changed j K) l p q
end Oka.Grauert.AnalyticSpace.Cohomology
