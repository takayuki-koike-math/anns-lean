module

public import ANNS.ChapterII.LocalDRTopCurrents
public import ANNS.ChapterII.LocalDRDeRham

/-! # ANNS II.3.65, II.3.73. Formula (85) and the actual integration map. -/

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
    [Group B] [TopologicalSpace B] {r : ℕ} [DistribMulAction B (Fin r → ℂ)]
    [SMulCommClass B ℂ (Fin r → ℂ)] [ContinuousSMul B (Fin r → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

/-- Formula (85), preserving the intermediate sheaf cohomology object. -/
def formula85 (q : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A q ≃ₗ[ℂ] Geometric c hc A K q :=
  (example_3_65_forms c hc A q).symm.trans (example_3_65_currents c hc A O K q)

theorem example_3_65_commutes (q p : ℕ) (h : q+p=n)
    (x : (H M q).obj (flatSheaf c hc A)) :
    example_3_65_currents c hc A O K q x =
      globalGeometricCohomologyMap c hc A O K q p h (example_3_65_forms c hc A q x) := by
  have e : currentComparison c hc A K q = topCurrents c hc A K q p h := by
    have hp : p=n-q := by omega
    subst p
    unfold currentComparison
    rw [dite_eq_left (show q ≤ n by omega)]
  rw [example_3_65_currents,LinearEquiv.trans_apply,e,ordinaryCurrent_induced]
  exact topCurrents_map c hc A O K q p h _

/-- The canonical comparison obtained from the two acyclic resolutions
is exactly the degree-signed integration map of Chapter I. -/
theorem formula85_apply (q p : ℕ) (h : q+p=n) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    formula85 c hc A O K q x = globalGeometricCohomologyMap c hc A O K q p h x := by
  rw [formula85,LinearEquiv.trans_apply,example_3_65_commutes c hc A O K q p h,
    LinearEquiv.apply_symm_apply]

end ANNS.ChapterII.LocalDeRham
