module

public import ANNS.ChapterI.ManifoldPullbackIntegral
public import ANNS.ChapterI.SupportIntegralCurrents
public import Mathlib.Topology.Maps.Proper.Basic

/-! # I.8.21: integration currents of proper smooth maps and submanifolds

A proper smooth map from an oriented manifold defines a current by integrating
the actual pullback of each test form. Properness supplies the compact source
bound; fixed-support continuity and support independence have been proved.
Proper embedded submanifolds are the inclusion-map specialization.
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

namespace ANNS.ManifoldPullback
open SmoothBundle ManifoldSimplexCurrents

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    (A : AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ) (hp : IsProperMap τ)
    {m : ℕ} (b : Module.Basis (Fin m) ℝ V)
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [Measure.IsAddHaarMeasure μ]
    {J : Type*} (c : J → OpenPartialHomeomorph N V) (O : OrientedAtlasIntegral.OrientedCover c)

local instance instProperManifoldCurrentsLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instProperManifoldCurrentsLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instProperManifoldCurrentsLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instProperManifoldCurrentsLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin m) x) :=
  fun _ ↦ inferInstance

def preimageCarrier (K : Compacts M) : Compacts N := ⟨τ ⁻¹' K,hp.isCompact_preimage K.isCompact⟩

def properFixedIntegral (K : Compacts M) : StrongDual ℂ (SmoothForms (m := m) A) :=
  fixedIntegral A τ hτ b μ c O (preimageCarrier τ hp K)

omit [T2Space M] in
theorem properFixedIntegral_support_independent (K L : Compacts M) (f : SmoothForms (m := m) A)
    (hK : f ∈ (A.formCover (Fin m)).supported K) (hL : f ∈ (A.formCover (Fin m)).supported L) :
    properFixedIntegral A τ hτ hp b μ c O K f=properFixedIntegral A τ hτ hp b μ c O L f :=
  fixedIntegral_support_independent A τ hτ b μ c O _ _ f
    (coefficients_supported_preimage A τ b c f hK) (coefficients_supported_preimage A τ b c f hL)

def properCurrent (K : CompactExhaustion M) : StrongDual ℂ ((A.formCover (Fin m)).TestSpace K) :=
  (A.formCover (Fin m)).supportedIntegralCurrent (properFixedIntegral A τ hτ hp b μ c O)
    (properFixedIntegral_support_independent A τ hτ hp b μ c O) K

theorem properCurrent_eq_fixed (K : CompactExhaustion M) (f : (A.formCover (Fin m)).TestSpace K)
    (L : Compacts M) (hf : f.val ∈ (A.formCover (Fin m)).supported L) :
    properCurrent A τ hτ hp b μ c O K f=
      fixedIntegral A τ hτ b μ c O (preimageCarrier τ hp L) f.val :=
  (A.formCover (Fin m)).supportedIntegralCurrent_apply (properFixedIntegral A τ hτ hp b μ c O)
    (properFixedIntegral_support_independent A τ hτ hp b μ c O) K f L hf

theorem properCurrent_apply (K : CompactExhaustion M) (f : (A.formCover (Fin m)).TestSpace K)
    (L : Compacts M) (hf : f.val ∈ (A.formCover (Fin m)).supported L) :
    properCurrent A τ hτ hp b μ c O K f=
      OrientedAtlasIntegral.integral c μ O (preimageCarrier τ hp L)
        (fun j ↦ coefficient A τ b (c j) f.val) :=
  (properCurrent_eq_fixed A τ hτ hp b μ c O K f L hf).trans (fixedIntegral_apply A τ hτ b μ c O _ f.val)

theorem properCurrent_change_exhaustion (K L : CompactExhaustion M)
    (f : (A.formCover (Fin m)).TestSpace K) :
    properCurrent A τ hτ hp b μ c O L ((A.formCover (Fin m)).changeExhaustion K L f)=
      properCurrent A τ hτ hp b μ c O K f := rfl

theorem properCurrent_change_source_cover {J' : Type*} (d : J' → OpenPartialHomeomorph N V)
    (P : OrientedAtlasIntegral.OrientedCover d) (K : CompactExhaustion M)
    (hpos : ∀ j k y,y ∈ ((c j).symm.trans (d k)).source →
      0 < (fderiv ℝ ((c j).symm.trans (d k)) y).det) :
    properCurrent A τ hτ hp b μ c O K=properCurrent A τ hτ hp b μ d P K := by
  apply ContinuousLinearMap.ext
  intro f
  let L := (A.formCover (Fin m)).sectionCarrier f
  have hf := (A.formCover (Fin m)).sectionCarrier_supported f
  rw [properCurrent_eq_fixed A τ hτ hp b μ c O K f L hf,
    properCurrent_eq_fixed A τ hτ hp b μ d P K f L hf]
  apply fixedIntegral_change_cover A τ hτ b μ c O d P _ f.val _ hpos
  intro x hx
  unfold scalarForm
  have hz : (A.formCover (Fin m)).glue f.val (τ x)=0 := hf _ hx
  rw [hz,map_zero]

variable [CompactSpace N]

def compactCurrent : StrongDual ℂ (SmoothForms (m := m) A) :=
  fixedIntegral A τ hτ b μ c O ⟨univ,isCompact_univ⟩

theorem properCurrent_eq_compactCurrent (K : CompactExhaustion M)
    (f : (A.formCover (Fin m)).TestSpace K) :
    properCurrent A τ hτ hp b μ c O K f=compactCurrent A τ hτ b μ c O f.val := by
  let L := (A.formCover (Fin m)).sectionCarrier f
  have hf := (A.formCover (Fin m)).sectionCarrier_supported f
  rw [properCurrent_eq_fixed A τ hτ hp b μ c O K f L hf]
  exact fixedIntegral_support_independent A τ hτ b μ c O _ _ f.val
    (coefficients_supported_preimage A τ b c f.val hf) (fun _ _ _ hx ↦ (hx (mem_univ _)).elim)

end ANNS.ManifoldPullback
