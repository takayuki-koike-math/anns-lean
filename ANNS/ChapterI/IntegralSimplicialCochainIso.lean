module

public import ANNS.ChapterI.IntegralSimplicialOrdinaryCohomology

/-! # Actual simplicial isomorphisms induce the literal cochain equivalences -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.Integral.SimplicialCochains

universe u v
variable {X Y : SSet.{u}} (F : Type v) [AddCommGroup F] (e : X ≅ Y)

def cochainIso (n : ℕ) : Cochain Y F n ≃ₗ[ℤ] Cochain X F n where
  toLinearMap := pullback F e.hom n
  invFun := pullback F e.inv n
  left_inv c := by
    funext s
    exact congrArg c (congrArg (fun f : Y ⟶ Y ↦ f.app _ s) e.inv_hom_id)
  right_inv c := by
    funext s
    exact congrArg c (congrArg (fun f : X ⟶ X ↦ f.app _ s) e.hom_inv_id)

def cohomologyIso (n : ℕ) : Cohomology Y F n ≃ₗ[ℤ] Cohomology X F n :=
  NonnegativeCohomology.cohomologyEquiv (differential Y F) (differential_square Y F)
    (differential X F) (differential_square X F) (cochainIso F e)
      (pullback_differential F e.hom) n

theorem cohomologyIso_toLinearMap (n : ℕ) :
    (cohomologyIso F e n).toLinearMap=cohomologyPullback F e.hom n := rfl

end ANNS.Integral.SimplicialCochains
