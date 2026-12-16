module

public import ANNS.ChapterII.OpenMVForms
public import ANNS.ChapterII.OpenMVMap
public import ANNS.ChapterII.LocalDRIntegration

/-! # ANNS II.3.65–67. The actual integration morphism on every open. No assumption on the cover. -/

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

include O K in
def localCurrent (U : Opens M) (q : ℕ) :
    SheafH c hc A U q ≃ₗ[ℂ] (currents c hc A).OpenCohomology U q :=
  (currents c hc A).localCompare (currents_resolution c hc A O K) U q

theorem localCurrent_induced (U : Opens M) (q : ℕ) (x : SheafH c hc A U q) :
    localCurrent c hc A O K U q x =
      integrationNonnegativeCohomology c hc A O K U q (localForms c hc A U q x) :=
  (integration c hc A O K).local_same (forms_resolution c hc A)
    (currents_resolution c hc A O K) rfl U q x

theorem integration_open (U : Opens M) (q : ℕ) :
    Function.Bijective (integrationNonnegativeCohomology c hc A O K U q) := by
  let e := (localForms c hc A U q).symm.trans (localCurrent c hc A O K U q)
  have he : ⇑(integrationNonnegativeCohomology c hc A O K U q) = ⇑e := by
    funext x
    obtain ⟨a,rfl⟩ := (localForms c hc A U q).surjective x
    rw [← localCurrent_induced]
    exact (congrArg (localCurrent c hc A O K U q)
      ((localForms c hc A U q).symm_apply_apply a)).symm
  rw [he]
  exact e.bijective

theorem localCurrent_restrict (i : V ≤ U) (q : ℕ) (x : SheafH c hc A U q) :
    localCurrent c hc A O K V q (localRes i q x) =
      (currents c hc A).openRestrict i q (localCurrent c hc A O K U q x) :=
  (currents c hc A).local_restrict (currents_resolution c hc A O K) i q x

theorem localCurrent_global (V : Opens M) (q : ℕ) (x : (H M q).obj (flatSheaf c hc A)) :
    localCurrent c hc A O K V q (globalRes V q x) =
      (currents c hc A).openRestrict le_top q (ordinaryCurrent c hc A O K q x) :=
  (currents c hc A).global_restrict (currents_resolution c hc A O K) V q x

end ANNS.ChapterII.LocalDeRham.OpenFlat
