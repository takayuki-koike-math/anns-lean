module

public import ANNS.ChapterII.RelativeCurrents
public import ANNS.ChapterII.LocalDROpenIndependent

/-! # ANNS II.3.73–74. Integration for every enlarging family of supports, including compact supports on all opens. -/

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

open CompactMV
namespace Relative
variable {U V : Opens M}

theorem supported_bijective (S : Supports M) (h : S.Enlarges) (q : ℕ) :
    Function.Bijective ((integration c hc A O K).inducedSupport S q) :=
  (integration c hc A O K).support_bijective S h (forms_resolution c hc A)
    (currents_resolution c hc A O K) rfl q

theorem relative_bijective (U : Opens M) (q : ℕ) :
    Function.Bijective ((integration c hc A O K).relativeMap U q) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin n → ℝ) M
  exact supported_bijective c hc A O K (withinOpen U) (enlarges U) q

def integrate (U : Opens M) (q : ℕ) :
    HdR c hc A U q ≃ₗ[ℂ] Hcurr c hc A U q :=
  LinearEquiv.ofBijective _ (relative_bijective c hc A O K U q)

theorem integrate_sheaf (U : Opens M) (q : ℕ)
    (x : (Hs (withinOpen U) q).obj (flatSheaf c hc A)) :
    integrate c hc A O K U q (sheafForms c hc A U q x) = sheafCurrents c hc A O K U q x := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin n → ℝ) M
  exact ((integration c hc A O K).support_induced (withinOpen U) (enlarges U)
    (forms_resolution c hc A) (currents_resolution c hc A O K) rfl q x).symm

theorem integrate_independent (L : CompactExhaustion M) (U : Opens M) (q : ℕ) :
    integrate c hc A O K U q = integrate c hc A O L U q := by
  apply LinearEquiv.ext
  intro x
  exact congrArg (fun f : (forms c hc A).Morphism (currents c hc A) ↦ f.relativeMap U q x)
    (integration_independent c hc A O K L)

theorem integrate_extend (i : U ≤ V) (q : ℕ) (x : HdR c hc A U q) :
    (currents c hc A).extend i q (integrate c hc A O K U q x) =
      integrate c hc A O K V q ((forms c hc A).extend i q x) :=
  (integration c hc A O K).relativeMap_extend i q x

theorem integrate_extendTop (U : Opens M) (q : ℕ) (x : HdR c hc A U q) :
    extendCurr c hc A U q (integrate c hc A O K U q x) =
      formula73 c hc A O K q (extendForms c hc A U q x) := by
  apply (compactCurrentComparison c hc A q).injective
  rw [formula73_apply,extendForms,extendCurr,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply]
  exact (integration c hc A O K).relativeMap_extendTop U q x

theorem integrate_top (q : ℕ) (x : HdR c hc A ⊤ q) :
    topCurr c hc A q (integrate c hc A O K ⊤ q x) =
      formula73 c hc A O K q (topForms c hc A q x) :=
  integrate_extendTop c hc A O K ⊤ q x

theorem integrate_boundary (h : U ⊔ V = ⊤) (q : ℕ) (x : CompactDeRham c hc A q) :
    currBoundary c hc A O K h q (formula73 c hc A O K q x) =
      integrate c hc A O K (U ⊓ V) (q+1) (formsBoundary c hc A h q x) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin n → ℝ) M
  obtain ⟨y,rfl⟩ := (topForms c hc A q).surjective x
  rw [← integrate_top,currBoundary_top,formsBoundary_top]
  exact (integration c hc A O K).boundary_natural (forms_resolution c hc A)
    (currents_resolution c hc A O K) h q y

end Relative

end ANNS.ChapterII.LocalDeRham
