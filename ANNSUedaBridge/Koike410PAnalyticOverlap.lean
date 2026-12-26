module

public import ANNSUedaBridge.Koike410POverlap

/-! # ANNS V.4.10. Regular transition maps in the reciprocal coordinates -/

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

theorem good_inv {u : X → ℂ} (g : A.Good u x) (e : u x ≠ 0) :
    A.Good (fun z => (u z)⁻¹) x := by
  unfold Good InChart at g ⊢
  exact g.inv (by rwa [Function.comp_apply,(A.chart x).e.left_inv (A.mem x)])

theorem good_den {p : X × ℂ} (hi : p.1 ∈ D.U i) (hj : p.1 ∈ D.U j) :
    (A.prod line).Good (den D i j) p := by
  have f := Atlas.fst A line p
  exact ((slope_good hi hj).comp (F := Prod.fst) f).add
    (((D.translation hi hj).comp (F := Prod.fst) f).smul (line_iff.mp (Atlas.snd A line p)))

theorem good_quotient {p : X × ℂ} (hi : p.1 ∈ D.U i) (hj : p.1 ∈ D.U j)
    (a : den D i j p ≠ 0) :
    (A.prod line).RegularAt (A.prod line) (fun z => (z.1,z.2 / den D i j z)) p := by
  simp only [div_eq_mul_inv]
  exact (Atlas.fst A line p).pair
    (line_iff.mpr ((line_iff.mp (Atlas.snd A line p)).smul (good_inv (good_den hi hj) a)))

variable [T2Space X] [T2Space Y]

theorem regular_change {p : X × ℂ} (hj : p.1 ∈ D.U j)
    (b : param D j p ∈ (chart D i).source) :
    (A.prod line).RegularAt (A.prod line) (chart D i ∘ param D j) p := by
  obtain ⟨hi,e⟩ := (overlap hj).mp b
  apply (good_quotient hi hj e).congr
  filter_upwards [continuousAt_fst.preimage_mem_nhds ((D.U j).isOpen.mem_nhds hj),
    (param_continuous hj).preimage_mem_nhds ((chart D i).open_source.mem_nhds b)]
    with t a c using (transition_chart a c).symm

end Projective

end
end ANNS.ChapterV.Affine
