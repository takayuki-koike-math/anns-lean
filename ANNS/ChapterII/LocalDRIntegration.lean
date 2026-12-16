module

public import ANNS.ChapterII.LocalDRCurrentResolution
public import ANNS.ChapterII.LocalDRInduced

/-! # ANNS II.3.65, II.3.73. Integration induces the two canonical maps, including compact supports. -/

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

def ordinaryCurrent (q : ℕ) :
    (H M q).obj (flatSheaf c hc A) ≃ₗ[ℂ] (currents c hc A).Cohomology q :=
  (currents c hc A).ordinary (currents_resolution c hc A O K) q

def supportedCurrent (q : ℕ) :
    (Hc M q).obj (flatSheaf c hc A) ≃ₗ[ℂ] (currents c hc A).CompactCohomology q :=
  (currents c hc A).compactlySupported (currents_resolution c hc A O K) q

theorem ordinaryCurrent_induced (q : ℕ) (x : (H M q).obj (flatSheaf c hc A)) :
    ordinaryCurrent c hc A O K q x = integrationNonnegativeCohomology c hc A O K ⊤ q
      ((forms c hc A).ordinary (forms_resolution c hc A) q x) :=
  (integration c hc A O K).ordinary_induced (forms_resolution c hc A)
    (currents_resolution c hc A O K) rfl q x

theorem supportedCurrent_induced (q : ℕ) (x : (Hc M q).obj (flatSheaf c hc A)) :
    supportedCurrent c hc A O K q x = (integration c hc A O K).inducedCompact q
      ((forms c hc A).compactlySupported (forms_resolution c hc A) q x) :=
  (integration c hc A O K).compact_induced (forms_resolution c hc A)
    (currents_resolution c hc A O K) rfl q x

/-- The compactly supported integration map is an isomorphism even when M is not compact. -/
theorem supportedIntegration_bijective (q : ℕ) :
    Function.Bijective ((integration c hc A O K).inducedCompact q) := by
  let e := (forms c hc A).compactlySupported (forms_resolution c hc A) q
  have he : ⇑((integration c hc A O K).inducedCompact q) =
      ⇑(e.symm.trans (supportedCurrent c hc A O K q)) := by
    funext z
    obtain ⟨x,rfl⟩ := e.surjective z
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,supportedCurrent_induced]
  rw [he]
  exact LinearEquiv.bijective _

end ANNS.ChapterII.LocalDeRham
