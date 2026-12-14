module

public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# ANNS I.7.11 and mini-exercise I.7.13

The actual singular homology functor is used throughout. The proof of I.7.13
follows Appendix p. 839: transport to a point by homotopy invariance, then use
the alternating constant chain complex. Coefficients may be any object in an
additive category with coproducts and homology; the integer specialization is
provided explicitly.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

open CategoryTheory Limits ContinuousMap
open _root_.AlgebraicTopology

namespace ANNS.AlgebraicTopology

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasCoproducts.{w} C] [CategoryWithHomology C]

/-- Homotopic continuous maps induce the same map on actual singular homology. -/
theorem singularHomologyMap_homotopic {X Y : TopCat.{w}} {f g : X ⟶ Y}
    (h : TopCat.Homotopy f g) (R : C) (n : ℕ) :
    ((singularHomologyFunctor C n).obj R).map f =
      ((singularHomologyFunctor C n).obj R).map g :=
  h.congr_homologyMap_singularChainComplexFunctor R n

/-- The isomorphism induced by a homotopy equivalence, in every degree. -/
def singularHomologyIsoOfHomotopyEquiv {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (R : C) (n : ℕ) :
    ((singularHomologyFunctor C n).obj R).obj (TopCat.of X) ≅
      ((singularHomologyFunctor C n).obj R).obj (TopCat.of Y) where
  hom := ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom e.toFun)
  inv := ((singularHomologyFunctor C n).obj R).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp]
    exact (singularHomologyMap_homotopic (f := TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun)
      (g := 𝟙 (TopCat.of X)) e.left_inv.some R n).trans (CategoryTheory.Functor.map_id _ _)
  inv_hom_id := by
    rw [← Functor.map_comp]
    exact (singularHomologyMap_homotopic (f := TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun)
      (g := 𝟙 (TopCat.of Y)) e.right_inv.some R n).trans (CategoryTheory.Functor.map_id _ _)

/-- I.7.11: augmentation identifies degree-zero homology of a path-connected
space with the coefficient object. -/
def singularHomologyZeroIso (X : Type w) [TopologicalSpace X] [PathConnectedSpace X]
    (R : C) : ((singularHomologyFunctor C 0).obj R).obj (TopCat.of X) ≅ R :=
  asIso ((TopCat.of X).singularHomology₀ε R)

/-- Mini-exercise I.7.13: positive-degree homology of a contractible space vanishes. -/
theorem singularHomology_isZero_of_contractible (X : Type w) [TopologicalSpace X]
    [ContractibleSpace X] (R : C) (n : ℕ) (hn : n ≠ 0) :
    IsZero (((singularHomologyFunctor C n).obj R).obj (TopCat.of X)) := by
  let e : X ≃ₕ PUnit.{w + 1} := (ContractibleSpace.hequiv X PUnit).some
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    C n R (TopCat.of PUnit.{w + 1}) hn).of_iso
      (singularHomologyIsoOfHomotopyEquiv e R n)

/-- ANNS's integer-coefficient singular homology group, as an integer module. -/
abbrev IntegralSingularHomology (X : Type w) [TopologicalSpace X] (n : ℕ) :=
  ((singularHomologyFunctor.{w} (ModuleCat.{w} ℤ) n).obj
    (ModuleCat.of ℤ (ULift.{w} ℤ))).obj (TopCat.of X)

/-- Integer coefficients in degree zero; universe lifting only affects the carrier. -/
def integralSingularHomologyZeroIso (X : Type w) [TopologicalSpace X]
    [PathConnectedSpace X] : IntegralSingularHomology X 0 ≅
      ModuleCat.of ℤ (ULift.{w} ℤ) :=
  singularHomologyZeroIso X _

/-- The positive-degree answer to I.7.13 for the integer groups used in ANNS. -/
theorem integralSingularHomology_isZero_of_contractible (X : Type w)
    [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    IsZero (IntegralSingularHomology X n) :=
  singularHomology_isZero_of_contractible X _ n hn

end ANNS.AlgebraicTopology
