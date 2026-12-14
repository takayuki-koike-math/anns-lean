module

public import ANNS.ChapterI.NativeCechGluing
public import ANNS.ChapterI.NativeOpenDifferential

/-! # I.8.54: the native connection commutes with the Cech coboundary

The vertical operator is the actual connection on each intersection.
Compatibility uses locality of that operator, including for nontrivial
bundles; it is not an assumed morphism of abstract sheaves.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Bundle
open scoped ContDiff Manifold BigOperators

namespace ANNS.NativeCechForms
open BundleConnection.Primal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    (Γ : BundleConnection.PrimalAtlas A) {ι : Type*} (U : ι → Opens M)

def differential (p q : ℕ) : Cochain A U p q →ₗ[ℂ] Cochain A U (p+1) q where
  toFun a t := Open.d A Γ (intersection U t) p (a t)
  map_add' a b := by funext t; exact map_add _ _ _
  map_smul' z a := by
    funext t
    change Open.d A Γ _ _ (z • a t)=z • Open.d A Γ _ _ (a t)
    exact map_smul _ _ _

theorem differential_apply (p q : ℕ) (a : Cochain A U p q) (t : Fin (q+1) → ι) :
    differential A Γ U p q a t=Open.d A Γ (intersection U t) p (a t) := rfl

theorem differential_coboundary (p q : ℕ) (a : Cochain A U p q) :
    differential A Γ U p (q+1) (coboundary A U p q a)=
      coboundary A U (p+1) q (differential A Γ U p q a) := by
  funext t
  rw [differential_apply,coboundary_apply,coboundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,differential_apply,Open.restriction_d]

theorem augmentation_d (p : ℕ) (a : Open.Space A (ambient U) p) :
    differential A Γ U p 0 (augmentation A U p a)=
      augmentation A U (p+1) (Open.d A Γ (ambient U) p a) := by
  funext t
  exact (Open.restriction_d A Γ (intersection U t) (ambient U)
    (intersection_le_ambient U t) a).symm

end ANNS.NativeCechForms
