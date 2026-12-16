module

public import ANNS.ChapterII.LocalDRCompactBaseMap
public import ANNS.ChapterII.LocalDRCompactBaseForms
public import ANNS.ChapterII.LocalDRIntegrationIndependent

/-! # ANNS II.3.65, II.3.73. Chapter I comparison without a chosen finite cube cover. -/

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

variable [CompactSpace M]

def compactBaseIntegration (q : ℕ) :
    FlatPrimalDeRham.Cohomology c hc A q ≃ₗ[ℂ] CompactGeometric c hc A q :=
  (onCompactForms c hc A q).symm.trans (formula73 c hc A O K q)

theorem compactBaseIntegration_apply (q p : ℕ) (h : q+p=n)
    (x : FlatPrimalDeRham.Cohomology c hc A q) :
    compactBaseIntegration c hc A O K q x =
      compactGeometricCohomologyMap c hc A O K q p h x := by
  rw [compactBaseIntegration,LinearEquiv.trans_apply,formula73_compact c hc A O K q p h,
      ← onCompactForms_apply,LinearEquiv.apply_symm_apply]

theorem compactBaseIntegration_bijective (q p : ℕ) (h : q+p=n) :
    Function.Bijective (compactGeometricCohomologyMap c hc A O K q p h) := by
  have e : ⇑(compactGeometricCohomologyMap c hc A O K q p h) =
      ⇑(compactBaseIntegration c hc A O K q) :=
    funext fun x ↦ (compactBaseIntegration_apply c hc A O K q p h x).symm
  rw [e]
  exact (compactBaseIntegration c hc A O K q).bijective

theorem compactBaseIntegration_independent (L : CompactExhaustion M) (q : ℕ) :
    compactBaseIntegration c hc A O K q = compactBaseIntegration c hc A O L q := by
  rw [compactBaseIntegration,compactBaseIntegration,Supported.formula73_independent c hc A O K L]

theorem compactBaseIntegration_finite {ι : Type} (s : Finset ι) (U : ι → Opens M)
    (hgood : ∀ t : Finset ι, t.Nonempty → t ⊆ s →
      t.inf U=⊥ ∨ HasCubeChart c hc A (t.inf U)) (hcover : s.sup U=⊤)
    (q p : ℕ) (h : q+p=n) :
    compactBaseIntegration c hc A O K q =
      compactFiniteCubeIntegrationEquiv c hc A O K s U hgood hcover q p h := by
  apply LinearEquiv.ext
  intro x
  rw [compactBaseIntegration_apply c hc A O K q p h,compactFiniteCubeIntegrationEquiv_apply]

end ANNS.ChapterII.LocalDeRham
