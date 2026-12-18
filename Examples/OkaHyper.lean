import Oka.HyperGrauert
import Oka.HyperFlatBaseChange
import Oka.HyperSemicontinuity
import Oka.HyperDiscSample
import Oka.HyperArrowOpen

#check Oka.Grauert.Ringed.IsComplexSpace.hyper_grauert
#check Oka.Grauert.AnalyticSpace.Cohomology.flat_hyperChange
#check Oka.Grauert.AnalyticSpace.Cohomology.fibre_jump
#check Oka.Grauert.AnalyticSpace.Cohomology.finite_disc_test
#check Oka.Grauert.AnalyticSpace.Cohomology.derived_failure

#print axioms Oka.Grauert.Ringed.IsComplexSpace.hyper_grauert
#print axioms Oka.Grauert.AnalyticSpace.Cohomology.flat_hyperChange
#print axioms Oka.Grauert.AnalyticSpace.Cohomology.fibre_jump
#print axioms Oka.Grauert.AnalyticSpace.Cohomology.finite_disc_test
#print axioms Oka.Grauert.AnalyticSpace.Cohomology.derived_failure

-- For a proper map, coherence of the cohomology sheaves of K is sufficient.
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits
open Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed
open scoped Classical
attribute [local instance] HasDerivedCategory.standard

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {d : ℂ →+* Coeff R ⊤} {c : ℂ →+* Coeff S ⊤}
variable {f : TopCat.of X ⟶ TopCat.of Y} {σ : Arrow R S f}
variable (a : IsComplexSpace R d) (b : IsComplexSpace S c) (m : ComplexMap σ d c)
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))

include a b m in
example [T2Space X] (p : IsProperMap f) (t : ∀ i, Coherent R (coh K i)) (n : ℤ) :
    Coherent S ((derivedH (direct σ) n).obj K) :=
  a.hyper_grauert b m K p t n
