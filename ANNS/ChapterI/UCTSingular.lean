module

public import ANNS.ChapterI.UCTSequence
public import ANNS.ChapterI.SingularCohomology
public import ANNS.ChapterI.ExactSequenceTorsion

/-! # ANNS (20) and Mini-Exercise I.7.23 for ordinary singular (co)homology
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct
universe u v w

namespace ANNS.AlgebraicTopology

open UniversalCoefficients ChainCohomology
variable (X : Type) [TopologicalSpace X]

theorem free_chains (q : ℕ) : Module.Free ℤ ((integralSingularComplex X).X q) :=
  Module.Free.of_equiv
    (Integral.SimplicialCochains.chainDirectSumEquiv (TopCat.toSSet.obj (TopCat.of X)) q).symm

variable (G : Type) [AddCommGroup G]

abbrev evalSingular (q : ℕ) : SingularCohomology X G q →ₗ[ℤ]
    (IntegralSingularHomology X q →ₗ[ℤ] G) :=
  evaluation (integralSingularComplex X) G q

abbrev extInclusion (q : ℕ) : Ext (ModuleCat.of ℤ (IntegralSingularHomology X q))
    (ModuleCat.of ℤ G) 1 →ₗ[ℤ] SingularCohomology X G (q+1) :=
  (UniversalCoefficients.inclusion (integralSingularComplex X) G (free_chains X) q).toAddMonoidHom.toIntLinearMap

/-- Equation (20) on the actual singular complex, for arbitrary abelian coefficients. -/
theorem universal_coefficients (q : ℕ) : Injective (extInclusion X G q) ∧
    (extInclusion X G q).range = (evalSingular X G (q+1)).ker ∧
    Surjective (evalSingular X G (q+1)) :=
  by
    obtain ⟨hi,he,hs⟩ := short_exact _ G (free_chains X) q
    refine ⟨hi,?_,hs⟩
    ext x
    exact SetLike.ext_iff.mp he x

theorem universal_coefficients_zero : Bijective (evalSingular X G 0) :=
  zero_bijective _ _ (free_chains X)

theorem evalSurjective (q : ℕ) : Surjective (evalSingular X G q) :=
  onto _ _ (free_chains X) q

private def asAdd {R A B : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [ma : Module R A] [mb : Module R B] (e : A ≃ₗ[R] B) : A ≃+ B := e.toAddEquiv

/-- Appendix p.843. The finiteness assumption concerns only the preceding degree. -/
theorem cohomology_torsion (q : ℕ) [Module.Finite ℤ (IntegralSingularHomology X q)] :
    Nonempty (Submodule.torsion ℤ (SingularCohomology X ℤ (q+1)) ≃ₗ[ℤ]
      Submodule.torsion ℤ (IntegralSingularHomology X q)) := by
  obtain ⟨hi,he,_⟩ := universal_coefficients X ℤ q
  obtain ⟨e⟩ := ChapterI.miniExercise_5_6_pid ℤ (IntegralSingularHomology X q)
  let e₁ := e.toIntLinearEquiv (modM := AddCommGroup.toIntModule _) (modM₂ := (Submodule.torsion ℤ (IntegralSingularHomology X q)).module)
  let e₂ := ExactSequenceTorsion.torsionEquivOfKernel (C := IntegralSingularHomology X q)
    e₁ (extInclusion X ℤ q) (evalSingular X ℤ (q+1)) hi he
  let e₃ : Submodule.torsion ℤ (SingularCohomology X ℤ (q+1)) ≃+
      Submodule.torsion ℤ (IntegralSingularHomology X q) := asAdd (R := ℤ) (ma := (Submodule.torsion ℤ (SingularCohomology X ℤ (q+1))).module) (mb := (Submodule.torsion ℤ (IntegralSingularHomology X q)).module) e₂
  exact ⟨e₃.toIntLinearEquiv⟩

theorem mini_exercise_7_23 [Module.Finite ℤ (IntegralSingularHomology X 1)] :
    Nonempty (Submodule.torsion ℤ (SingularCohomology X ℤ 2) ≃ₗ[ℤ]
      Submodule.torsion ℤ (IntegralSingularHomology X 1)) :=
  cohomology_torsion X 1

end ANNS.AlgebraicTopology
