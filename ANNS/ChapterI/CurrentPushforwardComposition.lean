module

public import ANNS.ChapterI.ProperTestPullback

/-! # Functoriality of actual proper current pushforward

The native manifold chain rule proves pullback composition first. The identity
then passes to the Fréchet spaces, LF test spaces and their strong duals.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace ANNS.ManifoldFormMaps
open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable {E M V N W P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace V N]
    [TopologicalSpace P] [ChartedSpace W P] {p : ℕ}

theorem sectionPullback_id (η : Section (E := E) (M := M) p) :
    sectionPullback (V := E) id η=η := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [sectionPullback,mfderiv_id,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

theorem sectionPullback_comp (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ)
    (σ : P → N) (hσ : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ σ)
    (η : Section (E := E) (M := M) p) :
    sectionPullback (V := W) (τ ∘ σ) η=
      sectionPullback (E := V) (V := W) σ (sectionPullback (V := V) τ η) := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hc := mfderiv_comp x (hτ.mdifferentiable (by simp) _) (hσ.mdifferentiable (by simp) _)
  simp only [sectionPullback,ContinuousAlternatingMap.compContinuousLinearMap_apply,hc]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ N]
    [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ,W) ∞ P]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (G : SmoothBundle.AdaptedCenters (E := W) (Fin 1 → ℂ) (Trivial P (Fin 1 → ℂ)))

local instance instCurrentPushforwardComposition1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instCurrentPushforwardComposition2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instCurrentPushforwardComposition3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instCurrentPushforwardComposition4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance
local instance instCurrentPushforwardComposition5 : NormedAddCommGroup (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instCurrentPushforwardComposition6 : NormedSpace ℂ (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instCurrentPushforwardComposition7 : NormedSpace ℝ (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instCurrentPushforwardComposition8 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := V) (Trivial N (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance
local instance instCurrentPushforwardComposition9 : NormedAddCommGroup (DualFormBundle.Model (E := W) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instCurrentPushforwardComposition10 : NormedSpace ℂ (DualFormBundle.Model (E := W) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instCurrentPushforwardComposition11 : NormedSpace ℝ (DualFormBundle.Model (E := W) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instCurrentPushforwardComposition12 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := W) (Trivial P (Fin 1 → ℂ)) (Fin p) x) := fun _ ↦ inferInstance

theorem smoothPullback_id (f : SmoothForms (m := p) A) : smoothPullback A A id contMDiff_id f=f := by
  apply scalarForm_injective A
  rw [smoothPullback_scalarForm,sectionPullback_id]

variable (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ)
    (σ : P → N) (hσ : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ σ)

theorem smoothPullback_comp (f : SmoothForms (m := p) A) :
    smoothPullback A G (τ ∘ σ) (hτ.comp hσ) f=
      smoothPullback D G σ hσ (smoothPullback A D τ hτ f) := by
  apply scalarForm_injective G
  rw [smoothPullback_scalarForm,smoothPullback_scalarForm,smoothPullback_scalarForm,
    sectionPullback_comp τ hτ σ hσ]

variable (hpτ : IsProperMap τ) (hpσ : IsProperMap σ)
    (K : CompactExhaustion M) (L : CompactExhaustion N) (Q : CompactExhaustion P)

theorem testPullback_comp (f : (A.formCover (Fin p)).TestSpace K) :
    testPullback A G (τ ∘ σ) (hτ.comp hσ) (hpτ.comp hpσ) K Q f=
      testPullback D G σ hσ hpσ L Q (testPullback A D τ hτ hpτ K L f) :=
  Subtype.ext (smoothPullback_comp A D G τ hτ σ hσ f.val)

theorem currentPushforward_comp (T : StrongDual ℂ ((G.formCover (Fin p)).TestSpace Q)) :
    currentPushforward A G (τ ∘ σ) (hτ.comp hσ) (hpτ.comp hpσ) K Q T=
      currentPushforward A D τ hτ hpτ K L (currentPushforward D G σ hσ hpσ L Q T) := by
  apply ContinuousLinearMap.ext
  intro f
  change T (testPullback A G (τ ∘ σ) (hτ.comp hσ) (hpτ.comp hpσ) K Q f)=
    T (testPullback D G σ hσ hpσ L Q (testPullback A D τ hτ hpτ K L f))
  rw [testPullback_comp A D G τ hτ σ hσ hpτ hpσ K L Q]

end ANNS.ManifoldFormMaps
