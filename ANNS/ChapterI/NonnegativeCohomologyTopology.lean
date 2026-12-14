module

public import ANNS.ChapterI.NonnegativeCohomologyEquiv
public import ANNS.ChapterI.NonnegativeCohomologyExactness
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! # Continuous equivalences of the actual nonnegative cohomology quotients

Both topologies are the subspace topology on cycles followed by the quotient
topology by actual boundaries. No closed-range or Hausdorff hypothesis is
needed for this change of complex, including degree zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace ANNS.NonnegativeCohomology

variable {C D : ℕ → Type*} [∀ n,AddCommGroup (C n)] [∀ n,Module ℂ (C n)]
    [∀ n,TopologicalSpace (C n)]
    [∀ n,AddCommGroup (D n)] [∀ n,Module ℂ (D n)] [∀ n,TopologicalSpace (D n)]
    (δ : ∀ n,C n →ₗ[ℂ] C (n+1)) (hδ : ∀ n x,δ (n+1) (δ n x)=0)
    (ε : ∀ n,D n →ₗ[ℂ] D (n+1)) (hε : ∀ n x,ε (n+1) (ε n x)=0)
    (e : ∀ n,C n ≃L[ℂ] D n) (he : ∀ n x,e (n+1) (δ n x)=ε n (e n x))

def cyclesContinuousEquiv (n : ℕ) : cycles δ n ≃L[ℂ] cycles ε n :=
  { cyclesEquiv δ ε (fun n ↦ (e n).toLinearEquiv) he n with
    continuous_toFun := ((e n).continuous.comp continuous_subtypeVal).subtype_mk _
    continuous_invFun := ((e n).symm.continuous.comp continuous_subtypeVal).subtype_mk _ }

def cohomologyContinuousEquiv (n : ℕ) : Cohomology δ hδ n ≃L[ℂ] Cohomology ε hε n :=
  { cohomologyEquiv δ hδ ε hε (fun n ↦ (e n).toLinearEquiv) he n with
    continuous_toFun := by
      apply isQuotientMap_quot_mk.continuous_iff.mpr
      exact continuous_quot_mk.comp (cyclesContinuousEquiv δ ε e he n).continuous
    continuous_invFun := by
      apply isQuotientMap_quot_mk.continuous_iff.mpr
      exact continuous_quot_mk.comp (cyclesContinuousEquiv δ ε e he n).symm.continuous }

theorem cohomologyContinuousEquiv_classOf (n : ℕ) (x : cycles δ n) :
    cohomologyContinuousEquiv δ hδ ε hε e he n (classOf δ hδ n x)=
      classOf ε hε n (cyclesContinuousEquiv δ ε e he n x) := rfl

def zeroContinuousEquiv : Cohomology δ hδ 0 ≃L[ℂ] cycles δ 0 :=
  { zeroEquiv δ hδ with
    continuous_toFun := by
      apply isQuotientMap_quot_mk.continuous_iff.mpr
      exact continuous_id
    continuous_invFun := continuous_quot_mk }

theorem zeroContinuousEquiv_classOf (x : cycles δ 0) :
    zeroContinuousEquiv δ hδ (classOf δ hδ 0 x)=x := rfl

end ANNS.NonnegativeCohomology
