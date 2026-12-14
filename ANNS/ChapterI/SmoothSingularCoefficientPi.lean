module

public import ANNS.ChapterI.SimplicialCohomologyPi
public import ANNS.ChapterI.SmoothSingularGeneralComparison

/-! # Smooth/ordinary comparison for arbitrary products of complex coefficients

The isomorphism is the actual restriction to smooth singular simplices.
The proof uses componentwise cohomology, so it includes every finite rank
and does not add a vector-coefficient smoothing assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothSingular
open SimplicialCochains

universe u v w
variable (E : Type v) (M : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] (I : Type w)

def generalPiRestrictionEquiv (p : ℕ) :
    Cohomology (SmallSingular.singular M) (I → ℂ) p ≃ₗ[ℂ]
      Cohomology (simplicial E M) (I → ℂ) p :=
  (piCoefficientEquiv (SmallSingular.singular M) I ℂ p).trans
    ((LinearEquiv.piCongrRight (fun _ : I ↦ generalOrdinaryRestrictionEquiv E M p)).trans
      (piCoefficientEquiv (simplicial E M) I ℂ p).symm)

theorem generalPiRestrictionEquiv_apply (p : ℕ)
    (x : Cohomology (SmallSingular.singular M) (I → ℂ) p) :
    generalPiRestrictionEquiv E M I p x=cohomologyPullback (I → ℂ) (subcomplex E M).ι p x := by
  apply (piCoefficientEquiv (simplicial E M) I ℂ p).injective
  change (piCoefficientEquiv (simplicial E M) I ℂ p)
    ((piCoefficientEquiv (simplicial E M) I ℂ p).symm
      ((LinearEquiv.piCongrRight (fun _ : I ↦ generalOrdinaryRestrictionEquiv E M p))
        (piCoefficientEquiv (SmallSingular.singular M) I ℂ p x)))=_
  rw [LinearEquiv.apply_symm_apply]
  funext i
  exact (piCoefficientEquiv_pullback I ℂ (subcomplex E M).ι p x i).symm

theorem general_pi_restriction_bijective (p : ℕ) :
    Function.Bijective (cohomologyPullback (I → ℂ) (subcomplex E M).ι p) := by
  have he : cohomologyPullback (I → ℂ) (subcomplex E M).ι p=
      (generalPiRestrictionEquiv E M I p).toLinearMap := by
    apply LinearMap.ext
    intro x
    exact (generalPiRestrictionEquiv_apply E M I p x).symm
  rw [he]
  exact (generalPiRestrictionEquiv E M I p).bijective

def ordinarySmoothPiEquiv (p : ℕ) : AlgebraicTopology.SingularCohomology M (I → ℂ) p ≃ₗ[ℂ]
    Cohomology (simplicial E M) (I → ℂ) p :=
  (AlgebraicTopology.singularFunctionCohomologyEquiv M (I → ℂ) p).symm.trans
    (generalPiRestrictionEquiv E M I p)

end ANNS.SmoothSingular
