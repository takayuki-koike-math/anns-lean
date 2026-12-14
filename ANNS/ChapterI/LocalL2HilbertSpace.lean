module

public import ANNS.ChapterI.LocalL2Projection

/-! # The Hilbert topology on the actual locally L² quotient

The carrier is the existing quotient of measurable bundle sections, tagged
with the chosen square partition. Its norm is induced by actual localization.
The closed-range theorem proves completeness; no completion is used to define
this carrier.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B) (μ : Measure E) [μ.IsAddHaarMeasure]

def LocalL2Space (_P : SquareSmoothPartition (E := E) (fun j ↦ (C.chart j).source)) : Type _ :=
  C.locallyLpClasses μ 2

variable (P : SquareSmoothPartition (E := E) (fun j ↦ (C.chart j).source))

instance : AddCommGroup (C.LocalL2Space μ P) := inferInstanceAs (AddCommGroup (C.locallyLpClasses μ 2))
instance : Module ℂ (C.LocalL2Space μ P) := inferInstanceAs (Module ℂ (C.locallyLpClasses μ 2))

def localL2SpaceEquiv : C.LocalL2Space μ P ≃ₗ[ℂ] C.locallyLpClasses μ 2 := LinearEquiv.refl ℂ _

def localL2EmbeddingLM : C.LocalL2Space μ P →ₗ[ℂ] C.LocalL2JetSpace μ P :=
  (C.localL2JetLM μ P).comp (C.localL2SpaceEquiv μ P).toLinearMap

instance : NormedAddCommGroup (C.LocalL2Space μ P) :=
  NormedAddCommGroup.induced _ _ (C.localL2EmbeddingLM μ P)
    ((C.localL2JetLM_injective μ P).comp (C.localL2SpaceEquiv μ P).injective)

instance : NormedSpace ℂ (C.LocalL2Space μ P) := NormedSpace.induced ℂ _ _ (C.localL2EmbeddingLM μ P)
instance : InnerProductSpace ℂ (C.LocalL2Space μ P) := InnerProductSpace.induced (C.localL2EmbeddingLM μ P)

theorem localL2Space_norm (s : C.LocalL2Space μ P) :
    ‖s‖=C.localL2Norm μ P (C.localL2SpaceEquiv μ P s) := rfl

def localL2Embedding : C.LocalL2Space μ P →ₗᵢ[ℂ] C.LocalL2JetSpace μ P where
  toLinearMap := C.localL2EmbeddingLM μ P
  norm_map' _ := rfl

def localL2RangeEquiv : C.LocalL2Space μ P ≃ₗᵢ[ℂ] LinearMap.range (C.localL2JetLM μ P) where
  toLinearEquiv := (C.localL2SpaceEquiv μ P).trans
    (LinearEquiv.ofInjective (C.localL2JetLM μ P) (C.localL2JetLM_injective μ P))
  norm_map' _ := rfl

variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]

instance : CompleteSpace (C.LocalL2Space μ P) := by
  have : CompleteSpace (LinearMap.range (C.localL2JetLM μ P)) :=
    (C.localL2Jet_range_closed P μ).isComplete.completeSpace_coe
  exact (C.localL2RangeEquiv μ P).toIsometryEquiv.completeSpace

def reconstructLocalL2CLM : C.LocalL2JetSpace μ P →L[ℂ] C.LocalL2Space μ P :=
  ((C.localL2SpaceEquiv μ P).symm.toLinearMap.comp (C.reconstructLocalL2LM P μ)).mkContinuous
    ‖C.reconstructionProjection P μ‖ (by
      intro v
      change ‖C.localL2JetLM μ P (C.reconstructLocalL2 P μ v)‖ ≤ ‖C.reconstructionProjection P μ‖*‖v‖
      rw [← C.reconstructionProjection_eq P μ]
      exact (C.reconstructionProjection P μ).le_opNorm v)

theorem reconstructLocalL2CLM_localize (s : C.LocalL2Space μ P) :
    C.reconstructLocalL2CLM μ P (C.localL2Embedding μ P s)=s :=
  C.reconstructLocalL2_localize P μ s

theorem reconstructLocalL2CLM_surjective : Surjective (C.reconstructLocalL2CLM μ P) :=
  fun s ↦ ⟨C.localL2Embedding μ P s,C.reconstructLocalL2CLM_localize μ P s⟩

end ANNS.SmoothBundle.CoordinateCover
