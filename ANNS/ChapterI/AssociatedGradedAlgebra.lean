module

public import ANNS.ChapterI.AssociatedGradedRing
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-! # Homogeneous multiplication and the degree-one generators of gr_I(R) -/

@[expose] public noncomputable section

namespace ANNS.AssociatedGraded

open scoped DirectSum

variable {R : Type*} [CommRing R]

/-- Inclusion of a successive quotient as a homogeneous component. -/
def ofPiece (I : Ideal R) (n : ℕ) : Piece I n →ₗ[R] ANNS.Rees.gradedQuotient I :=
  (ringEquivDirectSum I).symm.toLinearMap.comp (DirectSum.lof R ℕ (Piece I) n)

theorem ofPiece_mk (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) :
    ofPiece I n (Submodule.Quotient.mk x) =
      Ideal.Quotient.mk _ (ANNS.Rees.homogeneous I n x) := by
  apply (ringEquivDirectSum I).injective
  simp [ofPiece, ringEquivDirectSum_mk, coefficients_homogeneous, DirectSum.lof_eq_of]

theorem ofPiece_injective (I : Ideal R) (n : ℕ) : Function.Injective (ofPiece I n) := by
  intro x y h
  have h' := congrArg (fun z => ringEquivDirectSum I z n) h
  simpa [ofPiece] using h'

/-- Products of homogeneous classes add their degrees and multiply representatives. -/
theorem ofPiece_mul (I : Ideal R) (m n : ℕ) (x : ↥(I ^ m)) (y : ↥(I ^ n)) :
    ofPiece I m (Submodule.Quotient.mk x) * ofPiece I n (Submodule.Quotient.mk y) =
      ofPiece I (m + n) (Submodule.Quotient.mk
        ⟨(x : R) * (y : R), by rw [pow_add]; exact Ideal.mul_mem_mul x.property y.property⟩) := by
  simp only [ofPiece_mk, ← map_mul, ANNS.Rees.homogeneous_mul]

/-- The homogeneous degree-`n` submodule of the associated graded ring. -/
def degree (I : Ideal R) (n : ℕ) : Submodule R (ANNS.Rees.gradedQuotient I) :=
  (ofPiece I n).range

instance quotientAlgebra (I : Ideal R) : Algebra (R ⧸ I) (ANNS.Rees.gradedQuotient I) :=
  Ideal.Quotient.algebraQuotientOfLEComap (Ideal.le_comap_map)

instance quotientScalarTower (I : Ideal R) :
    IsScalarTower R (R ⧸ I) (ANNS.Rees.gradedQuotient I) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- A chosen element of `I` placed in degree one of the Rees algebra. -/
def reesGenerator (I : Ideal R) (x : I) : reesAlgebra I :=
  ANNS.Rees.homogeneous I 1 ⟨x, by simp⟩

/-- Its class in `I/I²`, included in the associated graded ring. -/
def generator (I : Ideal R) (x : I) : ANNS.Rees.gradedQuotient I :=
  Ideal.Quotient.mk _ (reesGenerator I x)

theorem rees_generators {ι : Type*} (I : Ideal R) (x : ι → I)
    (hx : Ideal.span (Set.range fun i => (x i : R)) = I) :
    Algebra.adjoin R (Set.range fun i => reesGenerator I (x i)) = ⊤ := by
  apply (Subalgebra.map_injective (f := (reesAlgebra I).val) Subtype.val_injective)
  rw [← Algebra.adjoin_image, ← Set.range_comp, Algebra.map_top]
  rw [Subalgebra.range_val]
  simpa [reesGenerator, ANNS.Rees.homogeneous, Function.comp_def, ← Set.range_comp]
    using ANNS.Rees.generators I (Set.range fun i => (x i : R)) hx

/-- The images of any specified ideal generators generate `gr_I(R)` over `R/I`. -/
theorem generators {ι : Type*} (I : Ideal R) (x : ι → I)
    (hx : Ideal.span (Set.range fun i => (x i : R)) = I) :
    Algebra.adjoin (R ⧸ I) (Set.range fun i => generator I (x i)) = ⊤ := by
  have hr : Algebra.adjoin R (Set.range fun i => generator I (x i)) = ⊤ := by
    have h := congrArg (Subalgebra.map (Ideal.Quotient.mkₐ R
      (I.map (algebraMap R (reesAlgebra I))))) (rees_generators I x hx)
    rw [← Algebra.adjoin_image, ← Set.range_comp, Algebra.map_top,
      (AlgHom.range_eq_top _).mpr Ideal.Quotient.mk_surjective] at h
    exact h
  have hle : Algebra.adjoin R (Set.range fun i => generator I (x i)) ≤
      (Algebra.adjoin (R ⧸ I) (Set.range fun i => generator I (x i))).restrictScalars R :=
    Algebra.adjoin_le fun _ h => Algebra.subset_adjoin h
  apply top_unique
  intro z _
  apply hle
  rw [hr]
  trivial

end ANNS.AssociatedGraded
