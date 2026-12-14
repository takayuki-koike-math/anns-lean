module

public import ANNS.ChapterI.NativeOpenDifferential
public import ANNS.ChapterI.NativeOpenCompactExtension

/-! # The native connection depends only on the germ of a form

This identifies the derivative of a compact-neighborhood extension with
the actual derivative of the original local form at every point of K.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.BundleConnection.Primal.Open

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p : ℕ}

omit [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem coordinate_germ (α β : Section (E := E) (B := B) p)
    (j : A.Index) {x : M} (hx : x ∈ (A.chart j).source)
    (h : ∀ᶠ z in 𝓝 x,α z=β z) :
    coordinate A α j=ᶠ[𝓝 (A.chart j x)] coordinate A β j := by
  have ht : Tendsto (A.chart j).symm (𝓝 (A.chart j x)) (𝓝 x) := by
    have H := (A.chart j).continuousAt_symm ((A.chart j).map_source hx)
    change Tendsto (A.chart j).symm (𝓝 (A.chart j x)) (𝓝 ((A.chart j).symm (A.chart j x))) at H
    rwa [(A.chart j).left_inv hx] at H
  filter_upwards [ht.eventually h] with y hy
  exact coordinate_congr_at A α β j y hy

theorem d_eq_global_at (Γ : PrimalAtlas A) (U : Opens M) (α : Space A U p) (β : Forms A p)
    {x : M} (hx : x ∈ U) (h : ∀ᶠ z in 𝓝 x,α.val z=β.val z) :
    (d A Γ U p α).val x=(Primal.d A Γ p β).val x := by
  let j : A.Index := (A.modelCover.covers x).choose
  have hj : x ∈ (A.chart j).source := (A.modelCover.covers x).choose_spec
  apply coordinate_injective_at A _ _ j hj
  have hy : A.chart j x ∈ domain A U j := ⟨(A.chart j).map_source hj,by
    change (A.chart j).symm (A.chart j x) ∈ U
    rwa [(A.chart j).left_inv hj]⟩
  rw [d_coordinate A Γ U α j hy]
  change localD A Γ α.val j (A.chart j x)=coordinate A (Primal.smoothD A Γ β).val j (A.chart j x)
  rw [Primal.smoothD_coordinate A Γ β j hy.1]
  exact ConnectionForms.covariantExterior_eventuallyEq E _ p (Γ.matrix j)
    (coordinate_germ A α.val β.val j hj h)

variable [T2Space M] [SigmaCompactSpace M]

theorem compactExtension_d (Γ : PrimalAtlas A) (U : Opens M) (K : Compacts M)
    (hKU : (K : Set M) ⊆ U) (α : Space A U p) {x : M} (hx : x ∈ K) :
    (Primal.d A Γ p (compactExtension A U K hKU p α)).val x=(d A Γ U p α).val x := by
  symm
  apply d_eq_global_at A Γ U α _ (hKU hx)
  filter_upwards [compactExtension_eventuallyEq A U K hKU p α hx] with y hy
  exact hy.symm

end ANNS.BundleConnection.Primal.Open
