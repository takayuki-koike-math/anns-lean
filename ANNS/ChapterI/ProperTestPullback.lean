module

public import ANNS.ChapterI.ManifoldSmoothPullback
public import ANNS.ChapterI.DistributionExtension
public import Mathlib.Topology.Maps.Proper.Basic

/-! # I.8.22: proper pushforward of arbitrary scalar currents

Properness sends a fixed compact target support into a compact source support.
The LF universal property therefore proves continuity of the actual pullback.
Its strong-dual transpose acts on all currents, not only integration currents.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace ANNS.ManifoldFormMaps
open ManifoldSimplexCurrents

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ) {p : ℕ}

local instance instProperTestPullback1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instProperTestPullback2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instProperTestPullback3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instProperTestPullback4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance
local instance instProperTestPullback5 : NormedAddCommGroup (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instProperTestPullback6 : NormedSpace ℂ (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instProperTestPullback7 : NormedSpace ℝ (DualFormBundle.Model (E := V) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instProperTestPullback8 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := V) (Trivial N (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

def supportedPullback (K : Set M) :
    (A.formCover (Fin p)).supported K →L[ℂ] (D.formCover (Fin p)).supported (τ ⁻¹' K) :=
  ((smoothPullbackCLM A D τ hτ).comp ((A.formCover (Fin p)).supported K).subtypeL).codRestrict
    ((D.formCover (Fin p)).supported (τ ⁻¹' K))
    (fun f ↦ smoothPullback_supported A D τ hτ f.val f.property)

variable (hp : IsProperMap τ) (K : CompactExhaustion M) (L : CompactExhaustion N)

def testPullbackLM : (A.formCover (Fin p)).TestSpace K →ₗ[ℂ] (D.formCover (Fin p)).TestSpace L where
  toFun f := ⟨smoothPullback A D τ hτ f.val,by
    obtain ⟨S,hS,hf⟩ := f.property
    exact ⟨τ ⁻¹' S,hp.isCompact_preimage hS,smoothPullback_supported A D τ hτ f.val hf⟩⟩
  map_add' f g := Subtype.ext ((smoothPullbackLM A D τ hτ).map_add f.val g.val)
  map_smul' z f := Subtype.ext ((smoothPullbackLM A D τ hτ).map_smul z f.val)

def testPullback : (A.formCover (Fin p)).TestSpace K →L[ℂ] (D.formCover (Fin p)).TestSpace L where
  toLinearMap := testPullbackLM A D τ hτ hp K L
  cont := by
    apply ((A.formCover (Fin p)).testSpace_continuous_iff K (testPullbackLM A D τ hτ hp K L)).mpr
    intro n
    obtain ⟨m,hm⟩ := L.exists_superset_of_isCompact (hp.isCompact_preimage (K.isCompact n))
    have hc := ((D.formCover (Fin p)).stageInclusion L m).continuous.comp
      (((D.formCover (Fin p)).supportInclusion hm).continuous.comp
        (supportedPullback (p := p) A D τ hτ (K n)).continuous)
    convert hc using 1
    funext f
    apply Subtype.ext
    rfl

theorem testPullback_val (f : (A.formCover (Fin p)).TestSpace K) :
    (testPullback A D τ hτ hp K L f).val=smoothPullbackCLM A D τ hτ f.val := rfl

theorem testPullback_scalarForm (f : (A.formCover (Fin p)).TestSpace K) :
    scalarForm D (testPullback A D τ hτ hp K L f).val=sectionPullback τ (scalarForm A f.val) :=
  smoothPullback_scalarForm A D τ hτ f.val

def currentPushforward :
    StrongDual ℂ ((D.formCover (Fin p)).TestSpace L) →L[ℂ]
      StrongDual ℂ ((A.formCover (Fin p)).TestSpace K) :=
  Distribution.extend (testPullback A D τ hτ hp K L)

theorem currentPushforward_apply (T : StrongDual ℂ ((D.formCover (Fin p)).TestSpace L))
    (f : (A.formCover (Fin p)).TestSpace K) :
    currentPushforward A D τ hτ hp K L T f=T (testPullback A D τ hτ hp K L f) := rfl

theorem testPullback_changeExhaustion (K' : CompactExhaustion M) (L' : CompactExhaustion N)
    (f : (A.formCover (Fin p)).TestSpace K) :
    (D.formCover (Fin p)).changeExhaustion L L' (testPullback A D τ hτ hp K L f)=
      testPullback A D τ hτ hp K' L' ((A.formCover (Fin p)).changeExhaustion K K' f) := by
  apply Subtype.ext
  rfl

end ANNS.ManifoldFormMaps
