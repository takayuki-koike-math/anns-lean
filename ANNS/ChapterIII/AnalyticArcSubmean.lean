module

public import ANNS.ChapterIII.PshDiskDomain

/-! # ANNS III.2.90. One-variable submeans on ambient analytic arcs from III.2.83, entirely before any disk criterion for singular spaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Maximum

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent ComplexGeometry

variable {n m : ℕ} {U : Set (H n)} {f : H n → WithBot ℝ} {G : H n → ℝ}
    {D : Set ℂ} {z : ℂ} {ε r : ℝ} {γ : ℂ → H n}

theorem arc_psh (hu : IsOpen U) (hp : Psh U f)
    (hd : IsOpen D) (ha : AnalyticOnNhd ℂ γ D) (hm : MapsTo γ D U) :
    Atlas.line.PshOn (f ∘ γ) D := by
  intro p h
  have hc : AnalyticOnNhd ℂ (γ ∘ Atlas.lineHomeo.symm) (Atlas.lineHomeo.symm ⁻¹' D) :=
    fun y hy ↦ (ha _ hy).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt y)
  have ho := hd.preimage Atlas.lineHomeo.symm.continuous
  exact ⟨_,ho,show Atlas.lineHomeo.symm (Atlas.lineHomeo p) ∈ D from h,
    proposition_2_83 hp hu ho hc (fun _ h' ↦ hm h')⟩

theorem arc_subharmonic (hu : IsOpen U) (hp : Psh U f)
    (hd : IsOpen D) (ha : AnalyticOnNhd ℂ γ D) (hm : MapsTo γ D U) :
    SubharmonicOn (f ∘ γ) D :=
  Atlas.line_subharmonic (arc_psh hu hp hd ha hm)

theorem arc_mean (hu : IsOpen U) (hc : ContinuousOn G U)
    (hp : Psh U (Plane.ofReal G)) (ha : AnalyticAt ℂ γ z) (hz : γ z ∈ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), CircleIntegrable (G ∘ γ) z r ∧
      G (γ z) ≤ circleAverage (G ∘ γ) z r := by
  obtain ⟨D,hD,ho,hz'⟩ := _root_.mem_nhds_iff.mp
    (ha.eventually_analyticAt.and (ha.continuousAt.eventually (hu.eventually_mem hz)))
  have ht : AnalyticOnNhd ℂ γ D := fun _ hy ↦ (hD hy).1
  have hm : MapsTo γ D U := fun _ hy ↦ (hD hy).2
  have hs := arc_subharmonic hu hp ho ht hm
  have hg := hc.comp ht.continuousOn hm
  filter_upwards [small_discs (ho.mem_nhds hz')] with r hr
  exact ⟨(hg.mono (sphere_subset_closedBall.trans hr.2)).circleIntegrable hr.1.le,
    Plane.mean hg hs hr.1 hr.2⟩

end ANNS.ChapterIII.Plurisubharmonic.Maximum
