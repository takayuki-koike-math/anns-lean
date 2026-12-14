module

public import ANNS.ChapterI.NativeCechDifferential
public import ANNS.ChapterI.NativeCechRows
public import ANNS.ChapterI.LinearOpenPresheafEquiv

/-! # The actual native bundle form presheaf in the common Cech interface -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory Set Function TopologicalSpace Bundle
open scoped ContDiff Manifold

namespace ANNS.NativePrimalPresheaf
open BundleConnection.Primal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)

def presheaf (p : ℕ) : LinearOpenPresheaf M where
  obj W := ModuleCat.of ℂ (Open.Space A W p)
  restriction V W h := Open.restriction A V W h
  restriction_refl V := Open.restriction_refl A V
  restriction_comp V W X hVW hWX := Open.restriction_comp A V W X hVW hWX

variable {ι : Type*} (U : ι → Opens M)

theorem presheaf_coboundary (p q : ℕ) :
    (presheaf A p).coboundary U q=NativeCechForms.coboundary A U p q := by
  apply LinearMap.ext
  intro c
  funext t
  exact (LinearOpenPresheaf.coboundary_apply (presheaf A p) U q c t).trans
    (NativeCechForms.coboundary_apply A U p q c t).symm

theorem presheaf_augmentation (p : ℕ) :
    (presheaf A p).augmentation U=NativeCechForms.augmentation A U p := rfl

theorem presheaf_augmentationExact (p : ℕ) : (presheaf A p).AugmentationExact U := by
  constructor
  · exact NativeCechForms.augmentation_injective A U p
  · rw [presheaf_augmentation,presheaf_coboundary]
    exact NativeCechForms.augmentation_range A U p

variable [T2Space M] [SigmaCompactSpace M]

theorem presheaf_rows (p : ℕ) : (presheaf A p).RowsExact U := by
  intro q c hc
  rw [presheaf_coboundary] at hc
  obtain ⟨b,hb⟩ := (show c ∈ (NativeCechForms.coboundary A U p q).range from
    (NativeCechForms.row_exact A U p q).symm ▸ hc)
  exact ⟨b,by rw [presheaf_coboundary]; exact hb⟩

omit [T2Space M] [SigmaCompactSpace M] in
def presheafD [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (Γ : BundleConnection.PrimalAtlas A) (p : ℕ) :
    LinearOpenPresheaf.Hom (presheaf A p) (presheaf A (p+1)) where
  component W := Open.d A Γ W p
  natural V W h α := (Open.restriction_d A Γ V W h α).symm

end ANNS.NativePrimalPresheaf
