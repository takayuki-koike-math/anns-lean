module

public import ANNS.ChapterI.SmoothPrincipalSymbolBundle
public import ANNS.ChapterI.RealCotangentInclusion

/-! # ANNS I.8.26 on the actual real cotangent bundle

This exposes the real-covector statement from the more general complex-valued
construction. The fiber map is complex linear, smooth on the total bundle,
homogeneous of the declared differential order, and independent of all
coordinate and bundle-trivialization choices.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    {m : ℕ} (P : C.DifferentialOperator m)

def realPrincipalBundleMap (p : CotangentCoordinates.RealSpace (E := Fin n → ℝ) (M := M)) :
    TotalSpace ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) (fun x ↦ B x →L[ℂ] B x) :=
  C.principalBundleMap P (CotangentCoordinates.complexInclusion p)

theorem realPrincipalBundleMap_contMDiff :
    ContMDiff (𝓘(ℝ,Fin n → ℝ).prod 𝓘(ℝ,CotangentCoordinates.RealModel (E := Fin n → ℝ)))
      (𝓘(ℝ,Fin n → ℝ).prod 𝓘(ℝ,(Fin r → ℂ) →L[ℂ] (Fin r → ℂ))) ∞
      (C.realPrincipalBundleMap P) :=
  (C.principalBundleMap_contMDiff P).comp CotangentCoordinates.complexInclusion_contMDiff

omit [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem realPrincipalBundleMap_fiber (p : CotangentCoordinates.RealSpace (E := Fin n → ℝ) (M := M)) :
    (C.realPrincipalBundleMap P p).snd.toLinearMap=C.realPrincipalSymbol P p.proj p.snd := rfl

omit [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem realPrincipalSymbol_homogeneous (x : M)
    (ξ : TangentSpace 𝓘(ℝ,Fin n → ℝ) x →L[ℝ] ℝ) (t : ℝ) :
    C.realPrincipalSymbol P x (t • ξ)=(t : ℂ)^m • C.realPrincipalSymbol P x ξ := by
  have he : Complex.ofRealCLM.comp (t • ξ)=(t : ℂ) • Complex.ofRealCLM.comp ξ := by
    ext v
    simp only [ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul,Complex.ofRealCLM_apply,Complex.ofReal_mul]
  unfold realPrincipalSymbol
  rw [he,C.principalSymbol_homogeneous]

end ANNS.SmoothBundle.CoordinateCover
