module

public import ANNS.ChapterII.LocalDRCompactCurrents
public import ANNS.ChapterII.LocalDRDeRham

/-! # ANNS II.3.65, II.3.73. The compact integration isomorphism, with no compactness assumption on the manifold. -/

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

def formula73 (q : ℕ) : CompactDeRham c hc A q ≃ₗ[ℂ] CompactGeometric c hc A q :=
  (example_3_73_forms c hc A q).symm.trans (example_3_73_currents c hc A O K q)

theorem example_3_73_commutes (q : ℕ) (x : (Hc M q).obj (flatSheaf c hc A)) :
    compactCurrentComparison c hc A q (example_3_73_currents c hc A O K q x) =
      (integration c hc A O K).inducedCompact q
        ((compactFormComparison c hc A q).symm (example_3_73_forms c hc A q x)) := by
  rw [example_3_73_currents,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    example_3_73_forms,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact supportedCurrent_induced c hc A O K q x

theorem formula73_apply (q : ℕ) (x : CompactDeRham c hc A q) :
    compactCurrentComparison c hc A q (formula73 c hc A O K q x) =
      (integration c hc A O K).inducedCompact q ((compactFormComparison c hc A q).symm x) := by
  rw [formula73,LinearEquiv.trans_apply,example_3_73_commutes,LinearEquiv.apply_symm_apply]

theorem formula73_classOf (q : ℕ)
    (z : NonnegativeCohomology.cycles (forms c hc A).δc q) :
    compactCurrentComparison c hc A q (formula73 c hc A O K q
      (compactFormComparison c hc A q
        (NonnegativeCohomology.classOf _ (forms c hc A).sqc q z))) =
    NonnegativeCohomology.classOf _ (currents c hc A).sqc q
      (NonnegativeCohomology.cyclesMap (forms c hc A).δc (currents c hc A).δc
        (integration c hc A O K).onCompact (integration c hc A O K).comm_compact q z) := by
  rw [formula73_apply,LinearEquiv.symm_apply_apply]
  rfl

end ANNS.ChapterII.LocalDeRham
