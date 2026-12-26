module

public import ANNSUedaBridge.Koike410PSmooth

/-! # ANNS V.4.10. A smooth positive local frame norm and the square of the divisor radius -/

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

variable [T2Space X] [T2Space Y] [Nonempty Y] {t : D.Reduction} (P : Gauge t.unit)

/-- On the affine locus the canonical section does not vanish. -/
theorem smooth_off : (atlas D).RealCOn ∞ (radius P) (range (embed D)) := by
  intro z hz
  apply smooth_congr (smooth_comp (smooth_affine P _) (regular_finite hz))
  rw [← finite_source] at hz
  filter_upwards [(finite D).open_source.mem_nhds hz] with w hw
  exact congrArg (radius P) (embed_finite hw).symm

/-- The local frame is smooth through the divisor, including its zero set. -/
theorem smooth_factor (h : x ∈ D.U i) :
    ∃ W : Set (Total D), IsOpen W ∧ infinity D x ∈ W ∧ W ⊆ (chart D i).source ∧
      ∃ F : Total D → ℝ, (atlas D).RealCOn ∞ F W ∧ ∀ z ∈ W, 0 < F z ∧
        radius P z = ‖(chart D i z).2‖ * F z := by
  let W := (chart D i).source ∩ base D ⁻¹' (t.unit.U (i,x) : Set X)
  refine ⟨W,(chart D i).open_source.inter
    ((t.unit.U (i,x)).isOpen.preimage (continuous_base D)),
    ⟨(infinity_source x).mpr h,h,t.mem x⟩,inter_subset_left,frameNorm P i x ∘ chart D i,?_,?_⟩
  · rintro z ⟨hz,hu⟩
    exact smooth_comp (smooth_frame P (show (chart D i z).1 ∈ t.unit.U (i,x) by
      rw [chart_base hz];exact hu)) (regular_chart hz)
  rintro z ⟨hz,hu⟩
  change base D z ∈ t.unit.U (i,x) at hu
  exact ⟨frame_pos P (show (chart D i z).1 ∈ t.unit.U (i,x) by
    rwa [chart_base hz]),radius_in_chart P hz hu⟩

theorem smooth_square : (atlas D).RealCOn ∞ (fun z => radius P z ^ 2) univ := by
  intro z _
  rcases dichotomy D z with h | e
  · have hc := smooth_off P z h
    unfold RealCAt RealCIn at hc
    exact hc.pow 2
  obtain ⟨i,h⟩ := D.covers (base D z)
  obtain ⟨W,ho,hz,hsub,F,hF,hv⟩ := smooth_factor P h
  rw [e] at hz
  have g := smooth_good (regular_equation (hsub hz))
  have l := hF z hz
  unfold RealCAt RealCIn at l
  apply smooth_congr (f := fun y => ‖(chart D i y).2‖ ^ 2 * F y ^ 2)
    ((g.norm_sq ℂ).mul (l.pow 2))
  filter_upwards [ho.mem_nhds hz] with y hy
  rw [(hv y hy).2,mul_pow]

end Projective

end
end ANNS.ChapterV.Affine
