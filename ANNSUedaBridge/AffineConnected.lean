module

public import ANNSUedaBridge.AffineSublinear
public import Mathlib.Analysis.Complex.Convex

/-! # ANNS V.4.10. The superlevel end is connected. -/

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
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

theorem outside_connected {r : ℝ} (hr : 0 < r) :
    IsPreconnected {w : ℂ | r < ‖w‖} := by
  have he : Complex.exp '' {z : ℂ | Real.log r < z.re} = {w : ℂ | r < ‖w‖} := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      change r < ‖Complex.exp z‖
      rw [Complex.norm_exp]
      exact (Real.log_lt_iff_lt_exp hr).mp hz
    intro hw
    have h : r < ‖w‖ := hw
    refine ⟨Complex.log w,?_,Complex.exp_log (norm_pos_iff.mp (hr.trans h))⟩
    change Real.log r < (Complex.log w).re
    rw [Complex.log_re]
    exact Real.log_lt_log hr h
  rw [← he]
  exact (convex_halfSpace_re_gt _).isPreconnected.image _ Complex.continuous_exp.continuousOn

theorem Bundle.open_projection (D : Bundle A B J) : IsOpenMap D.π := by
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨i,hi⟩ := D.covers (D.π y)
  let F : X → Y := fun t => D.put i t (D.w i y)
  have hc : ContinuousAt F (D.π y) :=
    (D.lift (A.identity (D.π y))
      (show A.Good (fun _ => D.w i y) (D.π y) from analyticAt_const) hi).1
  have hm : F (D.π y) ∈ U := by unfold F; rw [D.recover hi]; exact hy
  filter_upwards [hc.eventually (hu.mem_nhds hm),(D.U i).isOpen.mem_nhds hi] with t ht hi'
  exact ⟨F t,ht,D.proj hi' _⟩

open Plurisubharmonic
variable {D : Bundle A B J} {x : X} {y : Y} {u : Y → WithBot ℝ}
namespace Gauge
variable (p : Gauge D)

theorem exterior_fiber {r : ℝ} (hr : 0 < r) (x : X) :
    IsPreconnected {z | D.π z = x ∧ r < p.ψ z} := by
  obtain ⟨i,hi⟩ := D.covers x
  let F := fun w : ℂ => D.put i x (w - p.h i x)
  have he : F '' {w : ℂ | r < ‖w‖} = {z | D.π z = x ∧ r < p.ψ z} := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨D.proj hi _,by unfold F;rw [p.coord_value hi,sub_add_cancel];exact hw⟩
    rintro ⟨hz,ht⟩
    have hm : D.π z ∈ D.U i := by rwa [hz]
    refine ⟨p.q i z,by rwa [p.local_value hm] at ht,?_⟩
    unfold F q
    rw [← hz,add_sub_cancel_right,D.recover hm]
  rw [← he]
  apply (outside_connected hr).image
  intro z _
  exact (((D.chart i).continuousAt_symm (D.member hi (z - p.h i x))).comp
    (f := fun w => (x,w - p.h i x))
    (continuousAt_const.prodMk_nhds (continuousAt_id.sub continuousAt_const))).continuousWithinAt

theorem open_end [PreconnectedSpace X] {r : ℝ} (hr : 0 < r) :
    IsPreconnected {y | r < p.ψ y} := by
  let H := {y | r < p.ψ y}
  have ho : IsOpen H := isOpen_lt continuous_const p.continuous
  intro U V hu hv he h₁ h₂
  have hh : univ ⊆ D.π '' (H ∩ U) ∪ D.π '' (H ∩ V) := by
    intro x _
    obtain ⟨z,hz,k⟩ := p.onto x (show 0 ≤ r+1 by positivity)
    have hm : z ∈ H := show r < p.ψ z from k.symm ▸ lt_add_one _
    exact (he hm).imp (fun h => ⟨z,⟨hm,h⟩,hz⟩) (fun h => ⟨z,⟨hm,h⟩,hz⟩)
  obtain ⟨x,_,⟨z,hz,hzx⟩,⟨w,hw,hwx⟩⟩ := isPreconnected_univ _ _
    (D.open_projection _ (ho.inter hu)) (D.open_projection _ (ho.inter hv)) hh
    (by rw [univ_inter];exact h₁.image _) (by rw [univ_inter];exact h₂.image _)
  obtain ⟨t,ht,hm⟩ := p.exterior_fiber hr x U V hu hv (fun _ j => he j.2)
    ⟨z,⟨hzx,hz.1⟩,hz.2⟩ ⟨w,⟨hwx,hw.1⟩,hw.2⟩
  exact ⟨t,ht.2,hm⟩

end Gauge

end
end ANNS.ChapterV.Affine
