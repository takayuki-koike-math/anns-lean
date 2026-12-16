module

public import ANNS.ChapterII.LocalDRLFTop
public import ANNS.ChapterII.LocalDRExhaustion

/-! # ANNS II.3.65, II.3.73. Formula (85) is compatible with the actual transpose of the LF change of tests. -/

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

variable (L : CompactExhaustion M)

abbrev changeGeometricMap :=
  DualComplex.changeMap A (c.nativeConnection hc A) (c.nativeConnection_parallel hc A) n K L

theorem changeGeometricMap_top (q p : ℕ) (h : q+p=n)
    (x : (currents c hc A).Cohomology q) :
    (HomologicalComplex.homologyMap (changeGeometricMap c hc A K L) q).hom
      (topCurrents c hc A K q p h x) = topCurrents c hc A L q p h x :=
  DualComplex.changeMap_top_signed A (c.nativeConnection hc A)
    (c.nativeConnection_parallel hc A) n K L (by simp) p q (by omega)
    (nonnegativeCurrentEquiv c hc A ⊤ q p h x)

theorem changeExhaustion_eq_map (q : ℕ) (x : Geometric c hc A K q) :
    changeExhaustion c hc A K L q x =
      (HomologicalComplex.homologyMap (changeGeometricMap c hc A K L) q).hom x := by
  by_cases hq : q ≤ n
  · obtain ⟨y,rfl⟩ := (currentComparison c hc A K q).surjective x
    rw [changeExhaustion,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    unfold currentComparison
    rw [dite_eq_left hq,dite_eq_left hq]
    exact (changeGeometricMap_top c hc A K L q (n-q) (by omega) y).symm
  · exact (FlatBundleCurrents.geometric_above A (c.nativeConnection hc A)
      (c.nativeConnection_parallel hc A) L n q (by omega)).elim _ _

theorem global_changeExhaustion (q p : ℕ) (h : q+p=n)
    (x : FlatPrimalDeRham.Cohomology c hc A q) :
    (HomologicalComplex.homologyMap (changeGeometricMap c hc A K L) q).hom
      (globalGeometricCohomologyMap c hc A O K q p h x) =
      globalGeometricCohomologyMap c hc A O L q p h x := by
  rw [← changeExhaustion_eq_map,← formula85_apply,← formula85_apply,changeExhaustion_formula85]

end ANNS.ChapterII.LocalDeRham
