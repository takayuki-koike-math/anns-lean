module

public import ANNSUedaBridge.Koike410PParameter

/-! # ANNS V.4.10. Domain and inverse of the reciprocal chart -/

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

variable [T2Space X] [T2Space Y]

theorem target_iff (t : X × ℂ) :
    t ∈ (chart D i).target ↔ t.1 ∈ D.U i :=
  ⟨fun b => b.2.1,fun b => ⟨⟨trivial,zero_domain _⟩,b,trivial⟩⟩

theorem source_iff (p : Total D) :
    p ∈ (chart D i).source ↔ base D p ∈ D.U i ∧
      (read D i p).2 ≠ OnePoint.some 0 := by
  change _ ∧ (_ ∈ univ ∧ (read D i p).2 ∈ atZero.target) ↔ _
  rw [zero_range]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,trivial,h.2⟩⟩

theorem infinity_source (x : X) : infinity D x ∈ (chart D i).source ↔ x ∈ D.U i :=
  (source_iff _).trans ⟨fun h => h.1,fun h => ⟨h,OnePoint.infty_ne_coe _⟩⟩

theorem embed_source (y : Y) :
    embed D y ∈ (chart D i).source ↔ D.π y ∈ D.U i ∧ D.w i y ≠ 0 := by
  rw [source_iff,read_embed]
  exact and_congr Iff.rfl (not_congr OnePoint.coe_eq_coe)

theorem chart_param (h : x ∈ D.U i) (z : ℂ) :
    chart D i (param D i (x,z)) = (x,z) :=
  (chart D i).right_inv ((target_iff _).mpr h)

theorem param_chart {p : Total D} (h : p ∈ (chart D i).source) :
    param D i (chart D i p) = p := (chart D i).left_inv h

theorem chart_infinity (h : x ∈ D.U i) :
    chart D i (infinity D x) = (x,0) := by
  rw [← param_zero D i x,chart_param h]

theorem chart_embed (h : D.π y ∈ D.U i) (v : D.w i y ≠ 0) :
    chart D i (embed D y) = (D.π y,(D.w i y)⁻¹) := by
  have e : param D i (D.π y,(D.w i y)⁻¹) = embed D y := by
    rw [param_ne _ _ _ (inv_ne_zero v), inv_inv, D.recover _ _ h]
  exact (congrArg (chart D i) e.symm).trans (chart_param h _)

theorem param_continuous {p : X × ℂ} (h : p.1 ∈ D.U i) : ContinuousAt (param D i) p :=
  (chart D i).symm.continuousAt ((target_iff _).mpr h)

end Projective

end
end ANNS.ChapterV.Affine
