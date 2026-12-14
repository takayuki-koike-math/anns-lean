module

public import ANNS.ChapterI.ManifoldFormPullback
public import ANNS.ChapterI.BundleCompactOperators
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Compact parameter integrals of genuine forms are continuous currents

The pullback into continuous functions on the compact parameter domain is
continuous by the already proved Fréchet closed graph theorem. Integration is
bounded by the domain measure times the actual uniform pullback norm.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology TopologicalSpace MeasureTheory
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

local instance instCompactManifoldFormCurrentsLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instCompactManifoldFormCurrentsLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instCompactManifoldFormCurrentsLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin r → ℂ) κ) := inferInstance
local instance instCompactManifoldFormCurrentsLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) B κ x) := fun _ ↦ inferInstance

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (σ : V → M) (v : κ → V) (z : ∀ x,B (σ x))
    {U : Set V} (hU : IsOpen U) (hσ : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ σ U)
    (hz : ContinuousOn (fun x ↦ (⟨σ x,z x⟩ : TotalSpace (Fin r → ℂ) B)) U)
    (K : Compacts V) (hKU : (K : Set V) ⊆ U)

def compactManifoldPullbackLM : (A.formCover κ).compatible →ₗ[ℂ] C(K,ℂ) where
  toFun f := ⟨fun x ↦ A.manifoldPullbackValue σ v z f x,
    (A.manifoldPullbackValue_continuous σ v z hU hσ hz f).comp_continuous
      continuous_subtypeVal (fun x ↦ hKU x.property)⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    exact (A.manifoldPullbackEvaluation σ v z x).map_add f g
  map_smul' a f := by
    apply ContinuousMap.ext
    intro x
    exact (A.manifoldPullbackEvaluation σ v z x).map_smul a f

def compactManifoldPullback : (A.formCover κ).compatible →L[ℂ] C(K,ℂ) where
  toLinearMap := A.compactManifoldPullbackLM σ v z hU hσ hz K hKU
  cont := (A.formCover κ).continuous_compactOperator _
    (fun x ↦ (A.manifoldPullbackEvaluation σ v z x).continuous)

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsLocallyFiniteMeasure μ]

include hU hσ hz hKU in
theorem manifoldPullback_integrable (f : (A.formCover κ).compatible) :
    IntegrableOn (A.manifoldPullbackValue σ v z f) K μ :=
  ((A.manifoldPullbackValue_continuous σ v z hU hσ hz f).mono hKU).integrableOn_compact K.isCompact

def compactManifoldIntegralLM : (A.formCover κ).compatible →ₗ[ℂ] ℂ where
  toFun f := ∫ x in K,A.manifoldPullbackValue σ v z f x ∂μ
  map_add' f g := by
    have he : A.manifoldPullbackValue σ v z (f+g)=
        A.manifoldPullbackValue σ v z f+A.manifoldPullbackValue σ v z g :=
      funext (fun x ↦ (A.manifoldPullbackEvaluation σ v z x).map_add f g)
    rw [he]
    exact integral_add (A.manifoldPullback_integrable σ v z hU hσ hz K hKU μ f)
      (A.manifoldPullback_integrable σ v z hU hσ hz K hKU μ g)
  map_smul' a f := by
    have he : A.manifoldPullbackValue σ v z (a • f)=a • A.manifoldPullbackValue σ v z f :=
      funext (fun x ↦ (A.manifoldPullbackEvaluation σ v z x).map_smul a f)
    rw [he]
    exact integral_smul a _

omit [BorelSpace V] in
theorem compactManifoldIntegral_bound (f : (A.formCover κ).compatible) :
    ‖∫ x in K,A.manifoldPullbackValue σ v z f x ∂μ‖ ≤
      μ.real K * ‖A.compactManifoldPullback σ v z hU hσ hz K hKU f‖ := by
  rw [mul_comm]
  exact norm_setIntegral_le_of_norm_le_const K.isCompact.measure_lt_top
    (fun x hx ↦ (A.compactManifoldPullback σ v z hU hσ hz K hKU f).norm_coe_le_norm ⟨x,hx⟩)

def compactManifoldCurrent : StrongDual ℂ ((A.formCover κ).compatible) where
  toLinearMap := A.compactManifoldIntegralLM σ v z hU hσ hz K hKU μ
  cont := by
    let R := A.compactManifoldPullback σ v z hU hσ hz K hKU
    let q : Seminorm ℂ ((A.formCover κ).compatible) :=
      (μ.real K).toNNReal • (normSeminorm ℂ C(K,ℂ)).comp R.toLinearMap
    apply (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp
      (A.compactManifoldIntegralLM σ v z hU hσ hz K hKU μ)
    intro _
    apply Seminorm.continuous_of_le (q := q)
    · change Continuous (fun f ↦ ((μ.real K).toNNReal : ℝ)*‖R f‖)
      have hn : Continuous (norm : C(K,ℂ) → ℝ) := @continuous_norm C(K,ℂ) inferInstance
      exact continuous_const.mul (hn.comp R.continuous)
    · intro f
      change ‖∫ x in K,A.manifoldPullbackValue σ v z f x ∂μ‖ ≤
        ((μ.real K).toNNReal : ℝ)*‖R f‖
      rw [Real.coe_toNNReal (μ.real K) (show 0 ≤ μ.real K from ENNReal.toReal_nonneg)]
      exact A.compactManifoldIntegral_bound σ v z hU hσ hz K hKU μ f

theorem compactManifoldCurrent_apply (f : (A.formCover κ).compatible) :
    A.compactManifoldCurrent σ v z hU hσ hz K hKU μ f=
      ∫ x in K,(A.formCover κ).glue f (σ x)
        (fun i ↦ mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) σ x (v i)) (z x) ∂μ := rfl

theorem compactManifoldCurrent_vanishes_off_image (f : (A.formCover κ).compatible)
    (hf : ∀ y ∈ σ '' (K : Set V),(A.formCover κ).glue f y=0) :
    A.compactManifoldCurrent σ v z hU hσ hz K hKU μ f=0 := by
  rw [A.compactManifoldCurrent_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem K.isCompact.measurableSet] with x hx
  rw [hf _ (mem_image_of_mem σ hx)]
  rfl

end ANNS.SmoothBundle.AdaptedCenters
