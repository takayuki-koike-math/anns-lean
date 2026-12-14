module

public import ANNS.ChapterI.SprayIntegralCurve

/-! # I.8.3–6. Velocity and the second-order geodesic equation in all base charts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalGeometry

open Bundle IsManifold
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "MI" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle MI M
local notation "TI" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E))
local notation "TC" => chartAt (ModelProd E E)



def position (c : ℝ → TangentBundle 𝓘(ℝ,E) M) (t : ℝ) := (c t).proj

def HasVelocityOn (c : ℝ → TangentBundle 𝓘(ℝ,E) M) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasMFDerivAt 𝓘(ℝ,ℝ) MI (position c) t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (c t).snd)

variable {c : ℝ → TangentBundle 𝓘(ℝ,E) M} {s : Set ℝ} {t : ℝ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem HasVelocityOn.mfderiv (h : HasVelocityOn c s) (ht : t ∈ s) :
    mfderiv 𝓘(ℝ,ℝ) MI (position c) t 1=(c t).snd := by
  rw [(h t ht).mfderiv,ContinuousLinearMap.smulRight_apply]
  exact one_smul ℝ _

theorem HasVelocityOn.derivative (h : HasVelocityOn c s) (ht : t ∈ s) {p : TM}
    (hp : c t ∈ (TC p).source) :
    HasDerivAt (chartAt E p.proj ∘ position c) (chartPair p (c t)).2 t := by
  have hu : position c t ∈ (chartAt E p.proj).source :=
    (TangentBundle.mem_chart_source_iff _ _).mp hp
  have hd := (hasMFDerivAt_extChartAt (I:=MI) hu).comp t (h t ht)
  rw [hasDerivAt_iff_hasFDerivAt,← hasMFDerivAt_iff_hasFDerivAt]
  apply hd.congr_mfderiv
  ext
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    map_smul,mfderiv_chartAt_eq_tangentCoordChange hu,chartPair,tangent_value]
  rfl

variable [FiniteDimensional ℝ E] (g : NativeMetric E M)

def GeodesicOn (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ContinuousOn γ s ∧ ∀ p : M, ∀ t ∈ s, γ t ∈ (chartAt E p).source →
    HasDerivAt (chartAt E p ∘ γ) (deriv (chartAt E p ∘ γ) t) t ∧
    HasDerivAt (deriv (chartAt E p ∘ γ))
      ((coordinateMetric g p).spray.accel (chartAt E p (γ t)) (deriv (chartAt E p ∘ γ) t)) t

theorem velocity_of_integral (hs : IsOpen s)
    (h : IsMIntegralCurveOn (I:=TI) c (nativeSpray g) s) : HasVelocityOn c s := by
  intro t ht
  have hm := mem_chart_source (ModelProd E E) (c t)
  have hd := (chart_solution g h hs ht hm).position
  have he : (chartPair (c t) (c t)).2=(c t).snd := by
    rw [chartPair,tangent_value]
    exact tangentCoordChange_self (mem_extChartAt_source _)
  rw [comp_apply,he] at hd
  refine ⟨(FiberBundle.continuous_proj (F:=E) (E:=fun x : M ↦ TangentSpace MI x)).continuousAt.comp (h.isMIntegralCurveAt (hs.mem_nhds ht)).continuousAt,?_⟩
  apply HasDerivWithinAt.hasFDerivWithinAt
  simp only [mfld_simps,hasDerivWithinAt_univ,comp_def,extChartAt]
  exact hd

omit [FiniteDimensional ℝ E] in
theorem velocity_germ (hs : IsOpen s) (hc : ContinuousOn c s) (hv : HasVelocityOn c s)
    (ht : t ∈ s) {p : TM} (hp : c t ∈ (TC p).source) :
    deriv (chartAt E p.proj ∘ position c) =ᶠ[𝓝 t] fun a ↦ (chartPair p (c a)).2 := by
  filter_upwards [hs.mem_nhds ht,(hc.continuousAt (hs.mem_nhds ht)).preimage_mem_nhds
    ((TC p).open_source.mem_nhds hp)] with a ha hb
  exact (hv.derivative ha hb).deriv

end ANNS.NormalGeometry
