module

public import ANNS.ChapterI.SphereCover
public import ANNS.ChapterI.SingularHomology

/-! # Homological consequences of the proved geometry in I.7.17

These are actual singular-homology statements. The general Mayer-Vietoris
sequence and the remaining sphere-homology induction are not assumed here.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits

namespace ANNS.Spheres

def upperCapHomologyZeroIso (n : ℕ) :
    AlgebraicTopology.IntegralSingularHomology (upperCap n) 0 ≅ ModuleCat.of ℤ (ULift ℤ) := by
  have : ContractibleSpace (upperCap n) := (euclidean_caps_contractible n).1
  exact AlgebraicTopology.integralSingularHomologyZeroIso _

def lowerCapHomologyZeroIso (n : ℕ) :
    AlgebraicTopology.IntegralSingularHomology (lowerCap n) 0 ≅ ModuleCat.of ℤ (ULift ℤ) := by
  have : ContractibleSpace (lowerCap n) := (euclidean_caps_contractible n).2
  exact AlgebraicTopology.integralSingularHomologyZeroIso _

theorem upperCapHomology_isZero (n q : ℕ) (hq : q ≠ 0) :
    IsZero (AlgebraicTopology.IntegralSingularHomology (upperCap n) q) := by
  have : ContractibleSpace (upperCap n) := (euclidean_caps_contractible n).1
  exact AlgebraicTopology.integralSingularHomology_isZero_of_contractible _ q hq

theorem lowerCapHomology_isZero (n q : ℕ) (hq : q ≠ 0) :
    IsZero (AlgebraicTopology.IntegralSingularHomology (lowerCap n) q) := by
  have : ContractibleSpace (lowerCap n) := (euclidean_caps_contractible n).2
  exact AlgebraicTopology.integralSingularHomology_isZero_of_contractible _ q hq

def beltHomologyIso (n q : ℕ) :
    AlgebraicTopology.IntegralSingularHomology ↥(upperCap n ∩ lowerCap n) q ≅
      AlgebraicTopology.IntegralSingularHomology
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) q :=
  AlgebraicTopology.singularHomologyIsoOfHomotopyEquiv (euclidean_beltHomotopyEquiv n) _ q

end ANNS.Spheres
