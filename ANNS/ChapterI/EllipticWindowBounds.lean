module

public import ANNS.ChapterI.EllipticTestWindow
public import ANNS.ChapterI.EllipticChartProduct

/-! # A bounded L² functional has local Riesz representatives with no triviality assumption
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
open scoped ComplexConjugate
variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (hμ : IsRiemannianVolume n μ)
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
variable (j : C.Index) (K : Compacts (Chart n)) (hk : (K : Set (Chart n)) ⊆ (C.chart j).target)


include hk hμ in
theorem window_bound (hg : C.SmoothHermitian g) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ s : C.testWindow j K,(C.paired g μ s.val.val s.val.val).re ≤
      c * ‖C.windowL2 j K hk s‖^2 := by
  let D := C.metricBlock g C.canonicalDensity j
  have hd : ContinuousOn D K := continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦
    (((C.metricBlock_smooth g C.canonicalDensity hg C.canonicalDensity_smooth j a b).continuousOn).mono hk)
  obtain ⟨c,hc⟩ := K.isCompact.exists_bound_of_continuousOn hd
  refine ⟨(r:ℝ)^2 * max c 0,by positivity,?_⟩
  intro s
  rw [C.paired_chart g hμ j _ _ (.inl (C.testWindow_on j K hk s)),PiLp.norm_sq_eq_of_L2]
  exact gram_integral_upper D _ (C.windowL2_ae j K hk s)
    (fun y hy ↦ (hc y hy).trans (le_max_left _ _)) (fun y hy ↦
      funext fun a ↦ C.coordinate_inChart j (C.testWindow_inChart j K s) a y hy hk)

variable (L : C.compactSections →ₗ[ℂ] ℂ)
def IntegrallyBounded : Prop :=
  ∃ c : ℝ,0 ≤ c ∧ ∀ s, ‖L s‖^2 ≤ c * (C.paired g μ s.val s.val).re

include hk hμ in
theorem represent_window (hg : C.SmoothHermitian g) (hb : C.IntegrallyBounded g L (μ := μ)) :
    ∃ u : Fin r → L2Chart n,∀ s : C.compactSections,C.InChart j K s.val →
      L s = ∑ a,testPair (u a) (fun y ↦ C.coordinateValue s.val j y a) := by
  obtain ⟨c,hc,he⟩ := C.window_bound g hμ j K hk hg
  obtain ⟨d,hd,hb⟩ := hb
  have hi (s : C.testWindow j K) :
      ‖(L.comp (C.testWindow j K).subtype) s‖ ≤ Real.sqrt (d*c) * ‖C.windowL2 j K hk s‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ d*c),mul_assoc]
    exact (hb _).trans (mul_le_mul_of_nonneg_left (he s) hd)
  obtain ⟨u,hu⟩ := represent_dominated _ _ hi
  refine ⟨fun a ↦ u a,?_⟩
  intro s hs
  let t : C.testWindow j K := ⟨s,hs⟩
  refine (hu t).trans ?_
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ ↦
    (testPair_eq_inner (v := u a) EventuallyEq.rfl (C.windowL2_ae j K hk t a)).symm

end ANNS.SmoothBundle.CoordinateCover
