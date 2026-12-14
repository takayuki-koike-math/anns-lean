module

public import ANNS.ChapterI.AssociatedGradedModule
public import ANNS.ChapterI.DirectSumRanges
public import Mathlib.Algebra.GradedMulAction

/-! # Standard graded-ring and graded-module interfaces for ANNS I.5.13 -/

@[expose] public noncomputable section

namespace ANNS.AssociatedGraded

open scoped DirectSum

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

instance degreeGradedMonoid (I : Ideal R) : SetLike.GradedMonoid (degree I) where
  one_mem := by
    refine ⟨Submodule.Quotient.mk (⟨1, by simp⟩ : ↥(I ^ 0)), ?_⟩
    rw [ofPiece_mk]
    have h : ANNS.Rees.homogeneous I 0 (⟨1, by simp⟩ : ↥(I ^ 0)) = 1 := by
      apply Subtype.ext
      simp [ANNS.Rees.homogeneous]
    rw [h, map_one]
  mul_mem := by
    intro i j a b ha hb
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨_, (ofPiece_mul I i j x y).symm⟩

theorem degree_isInternal (I : Ideal R) : DirectSum.IsInternal (degree I) :=
  ANNS.DirectSumRanges.isInternal (ringEquivDirectSum I) (ofPiece I)
    (fun _ _ => by simp [ofPiece])

/-- The associated graded ring, with its actual internal grading. -/
instance gradedAlgebra (I : Ideal R) : GradedAlgebra (degree I) :=
  (degree_isInternal I).gradedAlgebra

/-- The inclusion of the `n`-th successive module quotient. -/
def moduleOfPiece (I : Ideal R) (n : ℕ) : ModulePiece I M n →ₗ[R] gradedModule I M :=
  (moduleEquivDirectSum I).symm.toLinearMap.comp (DirectSum.lof R ℕ (ModulePiece I M) n)

theorem moduleOfPiece_mk (I : Ideal R) (n : ℕ) (x : ↥(I ^ n • (⊤ : Submodule R M))) :
    moduleOfPiece I n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (ANNS.Rees.moduleHomogeneous I n x) := by
  apply (moduleEquivDirectSum I).injective
  simp [moduleOfPiece, moduleEquivDirectSum_mk, moduleCoefficients_homogeneous,
    DirectSum.lof_eq_of]

/-- Multiplication of homogeneous representatives defines the graded module action. -/
theorem ofPiece_smul (I : Ideal R) (i j : ℕ) (r : ↥(I ^ i))
    (x : ↥(I ^ j • (⊤ : Submodule R M))) :
    ofPiece I i (Submodule.Quotient.mk r) • moduleOfPiece I j (Submodule.Quotient.mk x) =
      moduleOfPiece I (i + j) (Submodule.Quotient.mk
        ⟨(r : R) • (x : M), by
          rw [pow_add, mul_smul]
          exact Submodule.smul_mem_smul r.property x.property⟩) := by
  rw [ofPiece_mk, moduleOfPiece_mk, moduleOfPiece_mk, Module.Quotient.mk_smul_mk,
    ANNS.Rees.homogeneous_smul]

/-- The degree-`n` homogeneous submodule of `gr_I(M)`. -/
def moduleDegree (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    Submodule R (gradedModule I M) := (moduleOfPiece I n).range

theorem moduleDegree_isInternal (I : Ideal R) : DirectSum.IsInternal (moduleDegree I M) :=
  ANNS.DirectSumRanges.isInternal (moduleEquivDirectSum I) (moduleOfPiece I)
    (fun _ _ => by simp [moduleOfPiece])

/-- The decomposition part of the graded module structure. -/
instance moduleDecomposition (I : Ideal R) : DirectSum.Decomposition (moduleDegree I M) :=
  (moduleDegree_isInternal I).chooseDecomposition

/-- The grading-compatible action of `gr_I(R)` on `gr_I(M)`. -/
instance gradedModuleAction (I : Ideal R) :
    SetLike.GradedSMul (degree I) (moduleDegree I M) where
  smul_mem := by
    intro i j a b ha hb
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨x, rfl⟩ := hb
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ r
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨_, (ofPiece_smul I i j r x).symm⟩

end ANNS.AssociatedGraded

namespace ANNS.ChapterI

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- ANNS I.5.13: the associated graded ring is Noetherian. -/
theorem example_5_13_ring [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (ANNS.Rees.gradedQuotient I) := inferInstance

/-- ANNS I.5.13: the associated graded module of a finite module is finite. -/
theorem example_5_13_module [IsNoetherianRing R] [Module.Finite R M] (I : Ideal R) :
    Module.Finite (ANNS.Rees.gradedQuotient I) (ANNS.AssociatedGraded.gradedModule I M) :=
  ANNS.AssociatedGraded.module_finite I

end ANNS.ChapterI
