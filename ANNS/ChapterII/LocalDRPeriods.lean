module

public import ANNS.ChapterII.LocalDRLine
public import ANNS.ChapterI.SmoothSingularDeRhamComparison
public import ANNS.ChapterI.NativeIdentityScalarDifferential

/-! # ANNS II.3.65, II.3.73. The singular and scalar de Rham legs of (86), using integration over smooth simplices. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B]
    [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)]
    [ContinuousSMul B (Fin 1 → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))

open NativeIdentityFlat Bundle
variable (ht : ∀ i j x, x ∈ c.U i → x ∈ c.U j → c.transition i j x = 1)
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

/-- I.8.54 with the original smooth-simplex period map and restriction
from ordinary singular cochains. No cover or triangulation is required. -/
def singularLeg (q : ℕ) :
    NativeOpenFlat.Cohomology c hc A ⊤ q ≃ₗ[ℂ]
      AlgebraicTopology.SingularCohomology M ℂ q :=
  (topScalarCohomologyEquiv c hc A ht D q).trans (SmoothSingular.deRhamOrdinaryPeriodEquiv D q)

def scalarOrdinary (q : ℕ) :
    (H M q).obj (constants M) ≃ₗ[ℂ] ManifoldDeRham.Cohomology D q :=
  (frameOrdinary c hc A (identityFrame c hc A ht) q).trans
    (scalarCohomologyEquiv c hc A ht D q)

def constantsSingular (q : ℕ) :
    (H M q).obj (constants M) ≃ₗ[ℂ] AlgebraicTopology.SingularCohomology M ℂ q :=
  (frameOrdinary c hc A (identityFrame c hc A ht) q).trans
    ((NativeOpenFlat.topCohomologyEquiv c hc A q).symm.trans (singularLeg c hc A ht D q))

def formula86_forms (q : ℕ) :
    AlgebraicTopology.SingularCohomology M ℂ q ≃ₗ[ℂ] ManifoldDeRham.Cohomology D q :=
  (singularLeg c hc A ht D q).symm.trans
    ((NativeOpenFlat.topCohomologyEquiv c hc A q).trans (scalarCohomologyEquiv c hc A ht D q))

theorem formula86_forms_apply (q : ℕ) (x : (H M q).obj (constants M)) :
    formula86_forms c hc A ht D q (constantsSingular c hc A ht D q x) =
      scalarOrdinary c hc A ht D q x := by
  simp only [formula86_forms,constantsSingular,scalarOrdinary,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]

theorem formula86_period (q : ℕ) (x : ManifoldDeRham.Cohomology D q) :
    (formula86_forms c hc A ht D q).symm x = SmoothSingular.ordinaryPeriodCohomology D q x := by
  change singularLeg c hc A ht D q ((topScalarCohomologyEquiv c hc A ht D q).symm x) = _
  rw [singularLeg,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem constantsSingular_period (q : ℕ) (x : (H M q).obj (constants M)) :
    constantsSingular c hc A ht D q x =
      SmoothSingular.ordinaryPeriodCohomology D q (scalarOrdinary c hc A ht D q x) := by
  rw [← formula86_period c hc A ht D,← formula86_forms_apply c hc A ht D,
    LinearEquiv.symm_apply_apply]

end ANNS.ChapterII.LocalDeRham
