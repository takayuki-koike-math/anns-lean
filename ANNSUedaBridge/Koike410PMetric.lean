module

public import ANNSUedaBridge.Koike410PSmoothRadius

/-! # ANNS V.4.10. The radius of a smooth divisor metric without a prescribed choice of frames -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

variable [T2Space X] [T2Space Y] [Nonempty Y]

/-- Local frame-norm description of a smooth metric on the divisor of infinity.
The frame over the finite locus is the canonical nonvanishing section itself. -/
structure MetricRadius (D : Presentation B J L) (r : Total D → ℝ) : Prop where
  positive : ∀ y, 0 < r (embed D y)
  off : (atlas D).RealCOn ∞ r (range (embed D))
  localFrame : ∀ i x, x ∈ D.U i →
    ∃ W : Set (Total D), IsOpen W ∧ infinity D x ∈ W ∧ W ⊆ (chart D i).source ∧
      ∃ F : Total D → ℝ, (atlas D).RealCOn ∞ F W ∧ ∀ z ∈ W, 0 < F z ∧
        r z = ‖(chart D i z).2‖ * F z

theorem metric_radius {t : D.Reduction} (P : Gauge t.unit) : MetricRadius D (radius P) :=
  ⟨radius_positive P,smooth_off P,fun _ _ h => smooth_factor P h⟩

namespace MetricRadius
variable {r : Total D → ℝ} (m : MetricRadius D r)
include m

theorem charts : InfinityCharts D (embed D) r := by
  constructor
  intro i x hx
  obtain ⟨W,ho,hz,_,F,hF,k⟩ := m.localFrame i x hx
  have hz' : param D i (x,0) ∈ W := by rwa [param_zero]
  have c : ContinuousAt (param D i) (x,0) := param_continuous hx
  refine ⟨param D i,F ∘ param D i,c,?_,(hF _ hz').continuousAt.comp c,(k _ hz').1,?_⟩
  · rw [param_zero];exact outside D x
  filter_upwards [c.preimage_mem_nhds (ho.mem_nhds hz'),
    continuousAt_fst.preimage_mem_nhds ((D.U i).isOpen.mem_nhds hx)] with p hp hi
  refine ⟨?_,fun _ hv => param_ne D i p.1 hv⟩
  rw [(k _ hp).2,chart_param hi p.2]
  rfl

theorem vanishes (z : Total D) : r z = 0 ↔ z ∈ range (infinity D) := by
  constructor
  · intro h
    rcases dichotomy D z with ⟨y,rfl⟩|e
    · exact ((m.positive y).ne' h).elim
    · exact ⟨_,e⟩
  rintro ⟨x,rfl⟩
  obtain ⟨i,h⟩ := D.covers x
  obtain ⟨_,_,hz,_,_,_,k⟩ := m.localFrame i x h
  rw [(k _ hz).2,chart_infinity h]
  simp

theorem continuous : Continuous r := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases dichotomy D z with h | e
  · exact (m.off z h).continuousAt
  obtain ⟨i,h⟩ := D.covers (base D z)
  obtain ⟨_,ho,hz,hsub,F,hF,k⟩ := m.localFrame i _ h
  rw [e] at hz
  apply (((chart D i).continuousAt (hsub hz)).snd.norm.mul (hF _ hz).continuousAt).congr
  filter_upwards [ho.mem_nhds hz] with y hy using (k _ hy).2.symm

theorem conclusions [ConnectedSpace X] [CompactSpace X] {b : A.Pure n}
    (g : Fundamental.Metric b) (hg : g.Kahler) (ht : LinearPart.Torsion L)
    (hn : ¬ D.HasSection) : Conclusions D n r :=
  of_charts g hg ht hn m.charts

end MetricRadius

end Projective

end
end ANNS.ChapterV.Affine
