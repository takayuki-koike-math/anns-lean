module

public import ANNS.ChapterI.WeightedManifoldPullback
public import ANNS.ChapterI.OrientedAtlasChanges

/-! # Global continuous integrals of actual pulled-back top forms

Finite smooth partitions give continuous functionals on all target forms for
every fixed compact source bound. Equality for different bounds, partitions,
and oriented chart covers follows from the proved Jacobian law.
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
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ)
    {m : ℕ} (b : Module.Basis (Fin m) ℝ V)
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [Measure.IsAddHaarMeasure μ]
    {J : Type*} (c : J → OpenPartialHomeomorph N V) (O : OrientedAtlasIntegral.OrientedCover c)

local instance instManifoldPullbackIntegralLocal1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instManifoldPullbackIntegralLocal2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instManifoldPullbackIntegralLocal3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instManifoldPullbackIntegralLocal4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin m) x) :=
  fun _ ↦ inferInstance

def fixedIntegral (K : Compacts N) : StrongDual ℂ (SmoothForms (m := m) A) := by
  classical
  let P := OrientedAtlasIntegral.compactPartition c O K
  exact ∑ i : P.Index,chartCurrent A τ hτ b (c (P.chart i)) (O.smooth _) (P.weight i)
    (P.weight i).property.continuous (P.compact i) (P.subordinate i) μ

theorem fixedIntegral_apply (K : Compacts N) (f : SmoothForms (m := m) A) :
    fixedIntegral A τ hτ b μ c O K f=
      OrientedAtlasIntegral.integral c μ O K (fun j ↦ coefficient A τ b (c j) f) := by
  simp only [fixedIntegral,sum_apply,chartCurrent_apply]
  rfl

include O in
omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ N] [T2Space N] [SigmaCompactSpace N]
  [MeasurableSpace V] [BorelSpace V] in
theorem coefficients_compatible (f : SmoothForms (m := m) A) :
    OrientedAtlasIntegral.Compatible c (fun j ↦ coefficient A τ b (c j) f) :=
  fun j k _ hy ↦ coefficient_mixed A τ b (c j) (c k) (O.smooth j) (O.smooth k) f hy

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ N] [T2Space N] [SigmaCompactSpace N]
  [MeasurableSpace V] [BorelSpace V] in
theorem coefficients_supported_preimage (f : SmoothForms (m := m) A)
    {K : Set M} (hf : f ∈ (A.formCover (Fin m)).supported K) :
    OrientedAtlasIntegral.Supported c (τ ⁻¹' K) (fun j ↦ coefficient A τ b (c j) f) :=
  fun j _ _ hy ↦ coefficient_supported A τ b (c j) f hf hy

theorem fixedIntegral_support_independent (K L : Compacts N) (f : SmoothForms (m := m) A)
    (hK : OrientedAtlasIntegral.Supported c K (fun j ↦ coefficient A τ b (c j) f))
    (hL : OrientedAtlasIntegral.Supported c L (fun j ↦ coefficient A τ b (c j) f)) :
    fixedIntegral A τ hτ b μ c O K f=fixedIntegral A τ hτ b μ c O L f := by
  rw [fixedIntegral_apply,fixedIntegral_apply]
  exact OrientedAtlasIntegral.integral_support_independent c μ O K L _
    (fun j ↦ coefficient_locallyIntegrable A τ hτ b μ (c j) (O.smooth j) f) hK hL
    (coefficients_compatible A τ b c O f)

theorem fixedIntegral_change_cover {J' : Type*} (d : J' → OpenPartialHomeomorph N V)
    (P : OrientedAtlasIntegral.OrientedCover d) (K : Compacts N) (f : SmoothForms (m := m) A)
    (hK : ∀ x ∉ K,scalarForm A f (τ x)=0)
    (hpos : ∀ j k y,y ∈ ((c j).symm.trans (d k)).source →
      0 < (fderiv ℝ ((c j).symm.trans (d k)) y).det) :
    fixedIntegral A τ hτ b μ c O K f=fixedIntegral A τ hτ b μ d P K f := by
  rw [fixedIntegral_apply,fixedIntegral_apply]
  have hC : OrientedAtlasIntegral.Supported c K (fun j ↦ coefficient A τ b (c j) f) := by
    intro j y _ hy
    change coefficient A τ b (c j) f y=0
    unfold coefficient form
    rw [hK _ hy]
    rfl
  have hD : OrientedAtlasIntegral.Supported d K (fun j ↦ coefficient A τ b (d j) f) := by
    intro j y _ hy
    change coefficient A τ b (d j) f y=0
    unfold coefficient form
    rw [hK _ hy]
    rfl
  exact OrientedAtlasIntegral.integral_change_cover μ c d O P K _ _
    (fun j ↦ coefficient_locallyIntegrable A τ hτ b μ (c j) (O.smooth j) f)
    (fun j ↦ coefficient_locallyIntegrable A τ hτ b μ (d j) (P.smooth j) f) hC hD hpos
    (fun j k _ hy ↦ coefficient_mixed A τ b (c j) (d k) (O.smooth j) (P.smooth k) f hy)

end ANNS.ManifoldPullback
