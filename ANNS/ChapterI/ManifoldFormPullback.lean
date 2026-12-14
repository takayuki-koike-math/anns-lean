module

public import ANNS.ChapterI.AdaptedFormSmooth
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Actual pullback coefficients of forms along manifold-valued parametrizations

The parameter map is only required to be smooth on an open neighborhood.
The coefficient vector is an ordinary continuous section along this map.
Continuity of the evaluated pullback is proved from mathlib's bundle APIs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.AdaptedCenters

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*}
    [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (A : AdaptedCenters (E := E) (Fin r → ℂ) B) {κ : Type*} [Fintype κ]

local instance instManifoldFormPullbackLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instManifoldFormPullbackLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instManifoldFormPullbackLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instManifoldFormPullbackLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B κ x) := fun _ ↦ inferInstance

def formFiberEvaluation (x : M) (w : κ → TangentSpace 𝓘(ℝ,E) x) (z : B x) :
    DualFormBundle.Fiber (E := E) B κ x →L[ℂ] ℂ where
  toFun η := η w z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_eval_const z).comp (continuous_eval_const w)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (σ : V → M) (v : κ → V) (z : ∀ x,B (σ x))

def manifoldPullbackValue (f : (A.formCover κ).compatible) (x : V) : ℂ :=
  (A.formCover κ).glue f (σ x) (fun i ↦ mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) σ x (v i)) (z x)

def manifoldPullbackEvaluation (x : V) : (A.formCover κ).compatible →L[ℂ] ℂ :=
  (formFiberEvaluation (σ x) (fun i ↦ mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) σ x (v i)) (z x)).comp
    ((A.formCover κ).globalEvaluation (σ x))

variable {U : Set V} (hU : IsOpen U) (hσ : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ σ U)
    (hz : ContinuousOn (fun x ↦ (⟨σ x,z x⟩ : TotalSpace (Fin r → ℂ) B)) U)

include hU hσ hz in
theorem manifoldPullbackValue_continuous (f : (A.formCover κ).compatible) :
    ContinuousOn (A.manifoldPullbackValue σ v z f) U := by
  intro x hx
  have hs := hσ.contMDiffAt (hU.mem_nhds hx)
  have hf := (A.form_glue_contMDiff κ f).contMDiffAt.comp x hs
  have hv (i : κ) : ContMDiffAt 𝓘(ℝ,V) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun y ↦ (⟨σ y,mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) σ y (v i)⟩ : TangentBundle 𝓘(ℝ,E) M)) x := by
    have hc : ContMDiffAt 𝓘(ℝ,V) (𝓘(ℝ,V).prod 𝓘(ℝ,V)) ∞
        (fun y ↦ (⟨y,v i⟩ : TangentBundle 𝓘(ℝ,V) V)) x :=
      contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
    exact (hs.contMDiffAt_tangentMap (X := ⟨x,v i⟩) (m := ∞) (by simp)).comp x hc
  have he := (hf.continuousAlternatingMap_bundle_apply hv).continuousAt.continuousWithinAt (s := U)
  have hh := he.clm_bundle_apply (hz x hx)
  exact ((continuous_snd.comp (Trivial.homeomorphProd M ℂ).continuous).continuousAt.comp_continuousWithinAt hh)

end ANNS.SmoothBundle.AdaptedCenters
