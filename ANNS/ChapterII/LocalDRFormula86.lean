module

public import ANNS.ChapterII.LocalDRScalarCurrentIso
public import ANNS.ChapterII.LocalDRPeriods
public import ANNS.ChapterII.LocalDRFormula85

/-! # ANNS II.3.65, II.3.73. Formula (86) through the original scalar de Rham and current complexes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] [DistribMulAction B (Fin 1 → ℂ)]
    [SMulCommClass B ℂ (Fin 1 → ℂ)] [ContinuousSMul B (Fin 1 → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

open NativeIdentityFlat Bundle
variable (ht : ∀ i j x, x ∈ c.U i → x ∈ c.U j → c.transition i j x = 1)
    (D : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def scalarCurrents (q : ℕ) :
    (H M q).obj (constants M) ≃ₗ[ℂ] ManifoldCurrents.GeometricCohomology D K n q :=
  ((H M q).mapIso (identityFrameIso c hc A ht)).toLinearEquiv.trans
    ((example_3_65_currents c hc A O K q).trans (ScalarDual.lf c hc A ht D K n q).symm)

def formula86 (q : ℕ) :
    ManifoldDeRham.Cohomology D q ≃ₗ[ℂ] ManifoldCurrents.GeometricCohomology D K n q :=
  (scalarCohomologyEquiv c hc A ht D q).symm.trans
    ((formula85 c hc A O K q).trans (ScalarDual.lf c hc A ht D K n q).symm)

def formula86_currents (q : ℕ) :
    AlgebraicTopology.SingularCohomology M ℂ q ≃ₗ[ℂ]
      ManifoldCurrents.GeometricCohomology D K n q :=
  (formula86_forms c hc A ht D q).trans (formula86 c hc A O K ht D q)

theorem formula86_apply (q : ℕ) (x : (H M q).obj (constants M)) :
    formula86 c hc A O K ht D q (scalarOrdinary c hc A ht D q x) =
      scalarCurrents c hc A O K ht D q x := by
  simp only [formula86,scalarOrdinary,frameOrdinary,identityFrameIso,scalarCurrents,
    formula85,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem formula86_commutes (q : ℕ) (x : (H M q).obj (constants M)) :
    formula86_currents c hc A O K ht D q (constantsSingular c hc A ht D q x) =
      scalarCurrents c hc A O K ht D q x := by
  rw [formula86_currents,LinearEquiv.trans_apply,formula86_forms_apply,formula86_apply]

theorem formula86_integration (q p : ℕ) (h : q+p=n)
    (x : FlatPrimalDeRham.Cohomology c hc A q) :
    ScalarDual.lf c hc A ht D K n q
      (formula86 c hc A O K ht D q (scalarCohomologyEquiv c hc A ht D q x)) =
    globalGeometricCohomologyMap c hc A O K q p h x := by
  rw [formula86,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply,formula85_apply c hc A O K q p h]

end ANNS.ChapterII.LocalDeRham
