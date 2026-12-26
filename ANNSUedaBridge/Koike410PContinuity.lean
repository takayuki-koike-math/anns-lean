module

public import ANNSUedaBridge.Koike410PLocalNorm
public import ANNSUedaBridge.Koike410PSection

/-! # ANNS V.4.10. Continuity of the projective radius on the entire total space -/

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

variable [T2Space X] [T2Space Y] {t : D.Reduction} (P : Gauge t.unit)

theorem radius_in_chart {z : Total D} {a : X} (h : z ∈ (chart D i).source)
    (u : base D z ∈ t.unit.U (i,a)) :
    radius P z = ‖(chart D i z).2‖ * frameNorm P i a (chart D i z) := by
  rw [← chart_base h] at u
  rw [← norm_param P u,param_chart h]

theorem continuous_radius : Continuous (radius P) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases dichotomy D z with ⟨y,rfl⟩|e
  · let _ : Nonempty Y := ⟨y⟩
    have h : embed D y ∈ (finite D).source := by
      rw [finite_source]; exact mem_range_self _
    have c := P.continuous.continuousAt.comp ((finite D).continuousAt h)
    have k : ContinuousAt (fun z => (Real.sqrt (1 + P.ψ (finite D z) ^ 2))⁻¹) (embed D y) :=
      (continuousAt_const.add (c.pow 2)).sqrt.inv₀ (by
        change Real.sqrt (1 + P.ψ (finite D (embed D y)) ^ 2) ≠ 0
        positivity)
    apply k.congr
    filter_upwards [(finite D).open_source.mem_nhds h] with p hp
    exact (radius_embed P (finite D p)).symm.trans (congrArg (radius P) (embed_finite hp))
  let a := base D z
  obtain ⟨i,h⟩ := D.covers a
  have hz : z ∈ (chart D i).source := by
    have k := (infinity_source (D := D) (i := i) _).mpr h
    change infinity D (base D z) ∈ _ at k
    rwa [e] at k
  have ha : base D z ∈ t.unit.U (i,a) := ⟨h,t.mem a⟩
  have hv : (chart D i z).1 ∈ t.unit.U (i,a) := by rwa [chart_base hz]
  have c := (chart D i).continuousAt hz
  apply (c.snd.norm.mul ((frame_continuous P hv).comp c)).congr
  filter_upwards [(chart D i).open_source.mem_nhds hz,
    (continuous_base D).continuousAt.preimage_mem_nhds
      ((t.unit.U (i,a)).isOpen.mem_nhds ha)] with p hp hu using (radius_in_chart P hp hu).symm

end Projective

end
end ANNS.ChapterV.Affine
