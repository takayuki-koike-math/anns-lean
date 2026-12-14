module

public import ANNS.ChapterI.FlatBundleCurrentComplex

/-! # Actual form and test spaces vanish above the dimension

An alternating map vanishes on a linearly dependent tuple. This proves the
dimension cutoff for Euclidean test forms and for smooth forms and LF tests
on any native finite-rank bundle, without choosing a global trivialization.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace Bundle
open scoped ContDiff Manifold Distributions

namespace ANNS.FormDegreeBounds

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem alternating_eq_zero (p : ℕ) (hp : Module.finrank ℝ E<p)
    (a : E [⋀^Fin p]→L[ℝ] F) : a=0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  exact a.toAlternatingMap.map_linearDependent v (fun hv ↦
    (not_le_of_gt hp) (by simpa using hv.fintype_card_le_finrank))

theorem alternating_subsingleton (p : ℕ) (hp : Module.finrank ℝ E<p) :
    Subsingleton (E [⋀^Fin p]→L[ℝ] F) :=
  ⟨fun a b ↦ (alternating_eq_zero p hp a).trans (alternating_eq_zero p hp b).symm⟩

theorem euclideanTests_subsingleton (U : Opens E) (p : ℕ) (hp : Module.finrank ℝ E<p) :
    Subsingleton (ExteriorDerivative.Tests E F p U) := by
  let := alternating_subsingleton (F := F) p hp
  exact ⟨fun η ζ ↦ TestFunction.ext (fun _ ↦ Subsingleton.elim _ _)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)

local instance instFormDegreeBoundsGroup (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFormDegreeBoundsComplex (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFormDegreeBoundsReal (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) (Fin p)) := inferInstance
local instance instFormDegreeBoundsFiber (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B (Fin p) x) := fun _ ↦ inferInstance

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem bundleForms_subsingleton (p : ℕ) (hp : Module.finrank ℝ E<p) :
    Subsingleton (BundleConnection.Forms A p) := by
  refine ⟨fun f g ↦ BundleConnection.forms_ext A f g ?_⟩
  intro j y _
  exact (alternating_eq_zero p hp _).trans (alternating_eq_zero p hp _).symm

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
  [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem bundleTests_subsingleton (K : CompactExhaustion M) (p : ℕ) (hp : Module.finrank ℝ E<p) :
    Subsingleton ((A.formCover (Fin p)).TestSpace K) := by
  let := bundleForms_subsingleton A p hp
  exact ⟨fun f g ↦ Subtype.ext (Subsingleton.elim _ _)⟩

end ANNS.FormDegreeBounds
