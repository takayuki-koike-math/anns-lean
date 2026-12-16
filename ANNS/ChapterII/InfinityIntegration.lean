module

public import ANNS.ChapterII.InfinityCurrents
public import ANNS.ChapterII.InfinityForms

/-! # ANNS II.3.72–73. The isomorphism at infinity is induced by actual integration on the complements. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.OpenFlat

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

open Diagram
set_option maxRecDepth 4096
variable {U V W : Opens M}
open CompactSequence (outside reverse)

def integrationAtInfinity (q : ℕ) :
    FormsAtInfinity c hc A q ≃ₗ[ℂ] CurrentsAtInfinity c hc A q :=
  (formsAtInfinity c hc A q).symm.trans (currentsAtInfinity c hc A O K q)

theorem integrationAtInfinity_apply (q : ℕ) (x : FormsAtInfinity c hc A q) :
    integrationAtInfinity c hc A O K q x = (integration c hc A O K).endMap q x := by
  obtain ⟨a,rfl⟩ := (formsAtInfinity c hc A q).surjective x
  rw [integrationAtInfinity,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact (integration c hc A O K).endMap_same (forms_resolution c hc A)
    (currents_resolution c hc A O K) rfl q a

theorem integrationAtInfinity_leg (C : Compacts M) (q : ℕ)
    (x : NativeOpenFlat.Cohomology c hc A (outside C) q) :
    integrationAtInfinity c hc A O K q (formLeg c hc A C q x) =
      (currents c hc A).endLeg C q (integrationNonnegativeCohomology c hc A O K (outside C) q x) := by
  rw [integrationAtInfinity_apply]
  exact (integration c hc A O K).endMap_leg C q x

theorem integrationAtInfinity_independent (L : CompactExhaustion M) (q : ℕ) :
    integrationAtInfinity c hc A O K q = integrationAtInfinity c hc A O L q := by
  rw [integrationAtInfinity,integrationAtInfinity,currentsAtInfinity_independent c hc A O K L q]

theorem integration_germ (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    integrationAtInfinity c hc A O K q (formGerm c hc A q x) =
      currentGerm c hc A K q (formula85 c hc A O K q x) := by
  obtain ⟨a,rfl⟩ := (example_3_65_forms c hc A q).surjective x
  rw [formGerm_compare,formula85,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    currentGerm_compare,integrationAtInfinity,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem integration_endBoundary (q : ℕ) (x : FormsAtInfinity c hc A q) :
    formula73 c hc A O K (q+1) (formBoundary c hc A q x) =
      currentBoundary c hc A O K q (integrationAtInfinity c hc A O K q x) := by
  obtain ⟨a,rfl⟩ := (formsAtInfinity c hc A q).surjective x
  rw [formBoundary_compare,integrationAtInfinity,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,currentBoundary_compare,formula73,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

end ANNS.ChapterII.LocalDeRham.OpenFlat
