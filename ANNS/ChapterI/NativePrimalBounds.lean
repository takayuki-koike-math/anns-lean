module

public import ANNS.ChapterI.NativePrimalForms
public import ANNS.ChapterI.FormDegreeBounds

/-! # The actual primal form space above the manifold dimension -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Bundle
open scoped ContDiff Manifold

namespace ANNS.FormDegreeBounds

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)

theorem primalForms_subsingleton (p : ℕ) (hp : Module.finrank ℝ E<p) :
    Subsingleton (BundleConnection.Primal.Forms A p) := by
  refine ⟨fun f g ↦ BundleConnection.Primal.forms_ext A f g ?_⟩
  intro j y _
  exact (alternating_eq_zero p hp _).trans (alternating_eq_zero p hp _).symm

end ANNS.FormDegreeBounds
