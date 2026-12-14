module

public import ANNS.ChapterI.NonnegativeCohomologyPi
public import ANNS.ChapterI.SimplicialOrdinaryCohomology

/-! # Product coefficients on actual simplicial and singular cohomology

The equivalence evaluates each coefficient component and is natural for
the actual simplicial pullback, in every degree and for arbitrary products.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
open CategoryTheory
open scoped Simplicial BigOperators

namespace ANNS.SimplicialCochains
open NonnegativeCohomology

universe u v w
variable (X : SSet.{u}) (I : Type v) (F : Type w) [AddCommGroup F] [Module ℂ F]

def piCochainEquiv (p : ℕ) : Cochain X (I → F) p ≃ₗ[ℂ] (I → Cochain X F p) where
  toFun c i s := c s i
  invFun c s i := c i s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem piCochainEquiv_d (p : ℕ) (c : Cochain X (I → F) p) :
    piCochainEquiv X I F (p+1) (differential X (I → F) p c)=
      piDifferential I (differential X F) p (piCochainEquiv X I F p c) := by
  funext i s
  change differential X (I → F) p c s i=differential X F p (fun t ↦ c t i) s
  simp only [differential_apply,Finset.sum_apply,Pi.smul_apply]

def piCoefficientEquiv (p : ℕ) : Cohomology X (I → F) p ≃ₗ[ℂ] (I → Cohomology X F p) :=
  (cohomologyEquiv (differential X (I → F)) (differential_square X (I → F))
    (piDifferential I (differential X F)) (piDifferential_square I (differential X F) (differential_square X F))
    (piCochainEquiv X I F) (piCochainEquiv_d X I F) p).trans
      (piCohomologyEquiv I (differential X F) (differential_square X F) p)

def coefficientCycle (p : ℕ) (c : cycles (differential X (I → F)) p) (i : I) :
    cycles (differential X F) p :=
  ⟨fun s ↦ c.val s i,by
    have h := congrFun (piCochainEquiv_d X I F p c.val) i
    rw [c.property,map_zero] at h
    exact h.symm⟩

theorem piCoefficientEquiv_classOf (p : ℕ) (c : cycles (differential X (I → F)) p) (i : I) :
    piCoefficientEquiv X I F p (classOf _ _ p c) i=
      classOf _ _ p (coefficientCycle X I F p c i) := rfl

variable {X} {Y : SSet.{u}} (f : X ⟶ Y)

theorem piCoefficientEquiv_pullback (p : ℕ) (c : Cohomology Y (I → F) p) (i : I) :
    piCoefficientEquiv X I F p (cohomologyPullback (I → F) f p c) i=
      cohomologyPullback F f p (piCoefficientEquiv Y I F p c i) := by
  refine Quotient.inductionOn c ?_
  intro a
  rfl

end ANNS.SimplicialCochains

namespace ANNS.AlgebraicTopology

universe u v w
variable (X : Type u) [TopologicalSpace X] (I : Type v) (F : Type w) [AddCommGroup F] [Module ℂ F]

def singularCohomologyPiEquiv (p : ℕ) : SingularCohomology X (I → F) p ≃ₗ[ℂ]
    (I → SingularCohomology X F p) :=
  (singularFunctionCohomologyEquiv X (I → F) p).symm.trans
    ((SimplicialCochains.piCoefficientEquiv (TopCat.toSSet.obj (TopCat.of X)) I F p).trans
      (LinearEquiv.piCongrRight (fun _ : I ↦ singularFunctionCohomologyEquiv X F p)))

end ANNS.AlgebraicTopology
