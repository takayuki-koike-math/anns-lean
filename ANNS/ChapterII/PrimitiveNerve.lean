module

public import ANNS.ChapterI.CechComplexCoefficients
public import ANNS.ChapterII.TopologicalComparisonQuotient

/-! # ANNS II.3.84. Complex and abelian-group models of the same nerve -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

open Set Function TopologicalSpace


namespace ANNS.ChapterII.Primitive

open OrderedCech.TopologicalComparison

variable {M : TopCat.{0}} {κ : Type} (U : κ → Opens M)

def rankOne (q : ℕ) :
    CechCochains.Cochain (sets U) ℂ q ≃ₗ[ℂ] CechCochains.Cochain (sets U) (Fin 1 → ℂ) q :=
  LinearEquiv.piCongrRight (fun _ ↦ (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm)

theorem rankOne_d (q : ℕ) (a : CechCochains.Cochain (sets U) ℂ q) :
    rankOne U (q+1) (CechComplexCoefficients.differential (sets U) ℂ q a) =
      CechComplexCoefficients.differential (sets U) (Fin 1 → ℂ) q (rankOne U q a) := by
  funext t
  change (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
    (CechComplexCoefficients.differential (sets U) ℂ q a t) = _
  rw [CechComplexCoefficients.differential_apply,CechComplexCoefficients.differential_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  rfl

def rankOneH (q : ℕ) :
    CechComplexCoefficients.Cohomology (sets U) ℂ q ≃ₗ[ℂ]
      CechComplexCoefficients.Cohomology (sets U) (Fin 1 → ℂ) q :=
  NonnegativeCohomology.cohomologyEquiv
    (CechComplexCoefficients.differential (sets U) ℂ)
    (CechComplexCoefficients.differential_square (sets U) ℂ)
    (CechComplexCoefficients.differential (sets U) (Fin 1 → ℂ))
    (CechComplexCoefficients.differential_square (sets U) (Fin 1 → ℂ))
    (rankOne U) (rankOne_d U) q

def underlying (q : ℕ) :
    CechComplexCoefficients.Cohomology (sets U) ℂ q ≃+
      Integral.CechComplexCoefficients.Cohomology (sets U) ℂ q := by
  cases q <;> exact AddEquiv.refl _

end ANNS.ChapterII.Primitive
