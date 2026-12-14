module

public import ANNS.ChapterI.SimplicialProjectiveChains
public import ANNS.ChapterI.IntegralChainCohomologyHomotopy
public import ANNS.ChapterI.IntegralSimplicialUniversalCoefficients

/-! # Integer simplicial homology comparison implies comparison for every abelian coefficient

The forward map is the literal function-cochain pullback. Projectivity of
the actual free integer chains removes any divisibility or field assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open CategoryTheory
open scoped Simplicial

namespace ANNS.Integral.SimplicialCochains
open ANNS.Integral.NonnegativeCohomology ANNS.Integral.ChainCohomology

universe u v
variable (F : Type v) [AddCommGroup F] {X Y : SSet.{u}} (f : X ⟶ Y)

theorem functionCohomologyEquiv_pullback (n : ℕ)
    (x : ComplexCohomology (integerComplex Y) F n) :
    functionCohomologyEquiv X F n
      (dualCohomologyMap F (SSet.chainComplexMap f (ModuleCat.of ℤ (ULift.{u} ℤ))) n x)=
      cohomologyPullback F f n (functionCohomologyEquiv Y F n x) := by
  refine Quotient.inductionOn x ?_
  intro a
  apply congrArg (classOf (differential X F) (differential_square X F) n)
  apply Subtype.ext
  change functionEquiv X F n
      (a.val.comp ((SSet.chainComplexMap f (ModuleCat.of ℤ (ULift.{u} ℤ))).f n).hom)=
    pullback F f n (functionEquiv Y F n a.val)
  apply (functionEquiv X F n).symm.injective
  rw [LinearEquiv.symm_apply_apply,functionEquiv_symm_pullback,LinearEquiv.symm_apply_apply]

def arbitraryCoefficientEquiv
    (h : ∀ n,Function.Bijective (SSet.homologyMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom)
    (n : ℕ) : Cohomology Y F n ≃ₗ[ℤ] Cohomology X F n :=
  (functionCohomologyEquiv Y F n).symm.trans
    ((dualCohomologyEquiv F (chainHomotopyEquivOfHomology f h) n).trans
      (functionCohomologyEquiv X F n))

theorem arbitraryCoefficientEquiv_apply
    (h : ∀ n,Function.Bijective (SSet.homologyMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom)
    (n : ℕ) (x : Cohomology Y F n) :
    arbitraryCoefficientEquiv F f h n x=cohomologyPullback F f n x := by
  change functionCohomologyEquiv X F n
      (dualCohomologyMap F (chainHomotopyEquivOfHomology f h).hom n
        ((functionCohomologyEquiv Y F n).symm x))=_
  rw [chainHomotopyEquivOfHomology_hom,functionCohomologyEquiv_pullback,
    LinearEquiv.apply_symm_apply]

theorem cohomologyPullback_bijective_arbitrary
    (h : ∀ n,Function.Bijective (SSet.homologyMap f (ModuleCat.of ℤ (ULift.{u} ℤ)) n).hom)
    (n : ℕ) : Function.Bijective (cohomologyPullback F f n) := by
  have he : cohomologyPullback F f n=(arbitraryCoefficientEquiv F f h n).toLinearMap := by
    apply LinearMap.ext
    intro x
    exact (arbitraryCoefficientEquiv_apply F f h n x).symm
  rw [he]
  exact (arbitraryCoefficientEquiv F f h n).bijective

end ANNS.Integral.SimplicialCochains
