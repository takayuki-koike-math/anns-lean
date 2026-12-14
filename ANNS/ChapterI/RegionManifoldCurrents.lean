module

public import ANNS.ChapterI.RegionAtlasIntegral
public import ANNS.ChapterI.ProperManifoldCurrents

/-! # Actual continuous integration currents of measurable regions

Coordinatewise restriction of the measure preserves local finiteness, so the
existing compact pullback functionals remain continuous. Finite partitions
assemble them into the indicator-restricted atlas integral. Properness then
gives an LF current, with support and oriented-cover independence proved.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.OrientedAtlasIntegral

theorem chartIntegral_restrict {V N : Type*} [NormedAddCommGroup V] [TopologicalSpace N]
    [MeasurableSpace V] [BorelSpace V] (c : OpenPartialHomeomorph N V) (μ : Measure V)
    (S : Set V) (hS : MeasurableSet S) (f : V → ℂ) (w : N → ℝ) :
    chartIntegral c (μ.restrict S) f w=chartIntegral c μ (S.indicator f) w := by
  unfold chartIntegral
  have he : (fun y ↦ w (c.symm y) • S.indicator f y)=
      S.indicator (fun y ↦ w (c.symm y) • f y) := by
    classical
    funext y
    by_cases hy : y ∈ S <;> simp [hy]
  rw [he,integral_indicator hS,Measure.restrict_restrict hS,
    Measure.restrict_restrict c.open_target.measurableSet,inter_comm]

end ANNS.OrientedAtlasIntegral

namespace ANNS.ManifoldPullback
open SmoothBundle ManifoldSimplexCurrents OrientedAtlasIntegral

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (τ : N → M) (hτ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ)
    {m : ℕ} (b : Module.Basis (Fin m) ℝ V)
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [Measure.IsAddHaarMeasure μ]
    {J : Type*} (c : J → OpenPartialHomeomorph N V) (O : OrientedCover c)
    {Ω : Set N} (R : RegionCharts c Ω)

local instance instRegionManifoldCurrents1 : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instRegionManifoldCurrents2 : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instRegionManifoldCurrents3 : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin m)) := inferInstance
local instance instRegionManifoldCurrents4 : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin m) x) := fun _ ↦ inferInstance

def fixedRegionIntegral (K : Compacts N) : StrongDual ℂ (SmoothForms (m := m) A) := by
  classical
  let P := compactPartition c O K
  exact ∑ i : P.Index,chartCurrent A τ hτ b (c (P.chart i)) (O.smooth _) (P.weight i)
    (P.weight i).property.continuous (P.compact i) (P.subordinate i) (μ.restrict (R.region (P.chart i)))

theorem fixedRegionIntegral_apply (K : Compacts N) (f : SmoothForms (m := m) A) :
    fixedRegionIntegral A τ hτ b μ c O R K f=
      R.integral μ O K (fun j ↦ coefficient A τ b (c j) f) := by
  simp only [fixedRegionIntegral,sum_apply,chartCurrent_apply,chartIntegral_restrict _ _ _ (R.measurable _)]
  rfl

theorem fixedRegionIntegral_support_independent (K L : Compacts N) (f : SmoothForms (m := m) A)
    (hK : Supported c K (fun j ↦ coefficient A τ b (c j) f))
    (hL : Supported c L (fun j ↦ coefficient A τ b (c j) f)) :
    fixedRegionIntegral A τ hτ b μ c O R K f=fixedRegionIntegral A τ hτ b μ c O R L f := by
  rw [fixedRegionIntegral_apply,fixedRegionIntegral_apply]
  exact R.integral_support_independent μ O K L _
    (fun j ↦ coefficient_locallyIntegrable A τ hτ b μ (c j) (O.smooth j) f) hK hL
    (coefficients_compatible A τ b c O f)

theorem fixedRegionIntegral_change_cover {J' : Type*} (d : J' → OpenPartialHomeomorph N V)
    (P : OrientedCover d) (S : RegionCharts d Ω) (K : Compacts N) (f : SmoothForms (m := m) A)
    (hK : Supported c K (fun j ↦ coefficient A τ b (c j) f))
    (hL : Supported d K (fun j ↦ coefficient A τ b (d j) f))
    (hpos : ∀ j k y,y ∈ ((c j).symm.trans (d k)).source →
      0 < (fderiv ℝ ((c j).symm.trans (d k)) y).det) :
    fixedRegionIntegral A τ hτ b μ c O R K f=fixedRegionIntegral A τ hτ b μ d P S K f := by
  rw [fixedRegionIntegral_apply,fixedRegionIntegral_apply]
  exact R.integral_change_cover μ O d S P K _ _
    (fun j ↦ coefficient_locallyIntegrable A τ hτ b μ (c j) (O.smooth j) f)
    (fun j ↦ coefficient_locallyIntegrable A τ hτ b μ (d j) (P.smooth j) f) hK hL hpos
    (fun j k _ hy ↦ coefficient_mixed A τ b (c j) (d k) (O.smooth j) (P.smooth k) f hy)

variable [T2Space M] (hp : IsProperMap τ)

def properFixedRegionIntegral (K : Compacts M) : StrongDual ℂ (SmoothForms (m := m) A) :=
  fixedRegionIntegral A τ hτ b μ c O R (preimageCarrier τ hp K)

omit [T2Space M] in
theorem properFixedRegionIntegral_support_independent (K L : Compacts M) (f : SmoothForms (m := m) A)
    (hK : f ∈ (A.formCover (Fin m)).supported K) (hL : f ∈ (A.formCover (Fin m)).supported L) :
    properFixedRegionIntegral A τ hτ b μ c O R hp K f=
      properFixedRegionIntegral A τ hτ b μ c O R hp L f :=
  fixedRegionIntegral_support_independent A τ hτ b μ c O R _ _ f
    (coefficients_supported_preimage A τ b c f hK) (coefficients_supported_preimage A τ b c f hL)

def properRegionCurrent (K : CompactExhaustion M) : StrongDual ℂ ((A.formCover (Fin m)).TestSpace K) :=
  (A.formCover (Fin m)).supportedIntegralCurrent (properFixedRegionIntegral A τ hτ b μ c O R hp)
    (properFixedRegionIntegral_support_independent A τ hτ b μ c O R hp) K

theorem properRegionCurrent_eq_fixed (K : CompactExhaustion M) (f : (A.formCover (Fin m)).TestSpace K)
    (L : Compacts M) (hf : f.val ∈ (A.formCover (Fin m)).supported L) :
    properRegionCurrent A τ hτ b μ c O R hp K f=
      fixedRegionIntegral A τ hτ b μ c O R (preimageCarrier τ hp L) f.val :=
  (A.formCover (Fin m)).supportedIntegralCurrent_apply (properFixedRegionIntegral A τ hτ b μ c O R hp)
    (properFixedRegionIntegral_support_independent A τ hτ b μ c O R hp) K f L hf

theorem properRegionCurrent_apply (K : CompactExhaustion M) (f : (A.formCover (Fin m)).TestSpace K)
    (L : Compacts M) (hf : f.val ∈ (A.formCover (Fin m)).supported L) :
    properRegionCurrent A τ hτ b μ c O R hp K f=
      R.integral μ O (preimageCarrier τ hp L) (fun j ↦ coefficient A τ b (c j) f.val) :=
  (properRegionCurrent_eq_fixed A τ hτ b μ c O R hp K f L hf).trans
    (fixedRegionIntegral_apply A τ hτ b μ c O R _ f.val)

theorem properRegionCurrent_change_exhaustion (K L : CompactExhaustion M)
    (f : (A.formCover (Fin m)).TestSpace K) :
    properRegionCurrent A τ hτ b μ c O R hp L ((A.formCover (Fin m)).changeExhaustion K L f)=
      properRegionCurrent A τ hτ b μ c O R hp K f := rfl

theorem properRegionCurrent_change_cover {J' : Type*} (d : J' → OpenPartialHomeomorph N V)
    (P : OrientedCover d) (S : RegionCharts d Ω) (K : CompactExhaustion M)
    (hpos : ∀ j k y,y ∈ ((c j).symm.trans (d k)).source →
      0 < (fderiv ℝ ((c j).symm.trans (d k)) y).det) :
    properRegionCurrent A τ hτ b μ c O R hp K=properRegionCurrent A τ hτ b μ d P S hp K := by
  apply ContinuousLinearMap.ext
  intro f
  let L := (A.formCover (Fin m)).sectionCarrier f
  have hf := (A.formCover (Fin m)).sectionCarrier_supported f
  rw [properRegionCurrent_eq_fixed A τ hτ b μ c O R hp K f L hf,
    properRegionCurrent_eq_fixed A τ hτ b μ d P S hp K f L hf]
  exact fixedRegionIntegral_change_cover A τ hτ b μ c O R d P S _ f.val
    (coefficients_supported_preimage A τ b c f.val hf)
    (coefficients_supported_preimage A τ b d f.val hf) hpos

end ANNS.ManifoldPullback
