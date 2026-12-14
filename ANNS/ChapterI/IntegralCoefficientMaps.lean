module

public import ANNS.ChapterI.IntegralSimplicialCochainIso
public import ANNS.ChapterI.IntegralCechComplexCoefficients

/-! # Literal change of abelian coefficients on simplicial and unrestricted Cech cochains -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped BigOperators Simplicial

namespace ANNS.Integral.SimplicialCochains

universe u v w
variable (X : SSet.{u}) {F : Type v} {G : Type w} [AddCommGroup F] [AddCommGroup G]
    (f : F →ₗ[ℤ] G)

def coefficientMap (q : ℕ) : Cochain X F q →ₗ[ℤ] Cochain X G q where
  toFun c s := f (c s)
  map_add' a b := by funext s; exact f.map_add _ _
  map_smul' z a := by funext s; exact f.map_smul z _

theorem coefficientMap_d (q : ℕ) (c : Cochain X F q) :
    coefficientMap X f (q+1) (differential X F q c)=differential X G q (coefficientMap X f q c) := by
  funext s
  change f (differential X F q c s)=_
  rw [differential_apply,map_sum,differential_apply]
  exact Finset.sum_congr rfl (fun i _ ↦ f.map_smul _ _)

def coefficientCohomology (q : ℕ) : Cohomology X F q →ₗ[ℤ] Cohomology X G q :=
  NonnegativeCohomology.cohomologyMap (differential X F) (differential_square X F)
    (differential X G) (differential_square X G) (coefficientMap X f) (coefficientMap_d X f) q

theorem coefficientCohomology_pullback {Y : SSet.{u}} (a : Y ⟶ X) (q : ℕ)
    (x : Cohomology X F q) :
    coefficientCohomology Y f q (cohomologyPullback F a q x)=
      cohomologyPullback G a q (coefficientCohomology X f q x) := by
  refine Quotient.inductionOn x (fun _ ↦ rfl)

end ANNS.Integral.SimplicialCochains

namespace ANNS.Integral.CechComplexCoefficients

variable {X κ F G : Type*} (U : κ → Set X) [AddCommGroup F] [AddCommGroup G]
    (f : F →ₗ[ℤ] G)

def coefficientMap (q : ℕ) : CechCochains.Cochain U F q →ₗ[ℤ] CechCochains.Cochain U G q where
  toFun c t := f (c t)
  map_add' a b := by funext t; exact f.map_add _ _
  map_smul' z a := by funext t; exact f.map_smul z _

theorem coefficientMap_d (q : ℕ) (c : CechCochains.Cochain U F q) :
    coefficientMap U f (q+1) (differential U F q c)=differential U G q (coefficientMap U f q c) := by
  funext t
  change f (differential U F q c t)=_
  rw [differential_apply,map_sum,differential_apply]
  exact Finset.sum_congr rfl (fun i _ ↦ f.map_smul _ _)

def coefficientCohomology (q : ℕ) : Cohomology U F q →ₗ[ℤ] Cohomology U G q :=
  NonnegativeCohomology.cohomologyMap (differential U F) (differential_square U F)
    (differential U G) (differential_square U G) (coefficientMap U f) (coefficientMap_d U f) q

end ANNS.Integral.CechComplexCoefficients
