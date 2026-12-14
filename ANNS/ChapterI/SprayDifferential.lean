module

public import ANNS.ChapterI.SprayTimeOne

/-! # I.8.3–6. The differential of the endpoint at every zero vector -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.NormalGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Spray

variable {S : Spray E}

variable (F : Family S) {x : E}

theorem Family.domain {z : E × E} (hz : z ∈ F.base) : z.1 ∈ S.domain := by
  have h := (F.solves _ hz 0 (by constructor <;> norm_num)).1
  rwa [F.initial _ hz] at h

theorem Family.target {z : E × E} (hz : z ∈ F.base) : F.endPoint z ∈ S.domain :=
  (F.solves _ hz 1 (by constructor <;> norm_num)).1

theorem Family.hderiv (hx : (x,0) ∈ F.base) (u : E) :
    fderiv ℝ F.endPoint (x,0) (u,0)=u := by
  let q (a : ℝ) := (x+a • u,(0:E))
  have hd : HasDerivAt (fun a : ℝ ↦ x+a • u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have hq : HasDerivAt q (u,0) 0 := hd.prodMk (hasDerivAt_const _ _)
  have he : q 0=(x,0) := by simp [q]
  have hm := F.open_base.mem_nhds (show q 0 ∈ F.base by rwa [he])
  have hc := ((F.endPoint_smooth.contDiffAt hm).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hq
  rw [he] at hc
  apply hc.unique
  apply hd.congr_of_eventuallyEq
  filter_upwards [hq.continuousAt.preimage_mem_nhds hm] with a ha
  exact F.zero (x:=x+a • u) ha

variable [FiniteDimensional ℝ E] [CompleteSpace E]

theorem Family.radial (hx : (x,0) ∈ F.base) (v : E) :
    HasDerivAt (fun a : ℝ ↦ F.endPoint (x,a • v)) v 0 := by
  obtain ⟨ε,hε,γ,hγ,hs⟩ := local_solution (x:=x) (F.domain hx) v
  have hd := (hs 0 (by constructor <;> linarith)).position
  rw [hγ] at hd
  apply hd.congr_of_eventuallyEq
  have hn : ∀ᶠ a : ℝ in 𝓝 0, (x,a • v) ∈ F.base := by
    have hc : Continuous (fun a : ℝ ↦ (x,a • v)) := by fun_prop
    exact (hc.tendsto 0).eventually (F.open_base.mem_nhds (by simpa using hx))
  filter_upwards [hn,Metric.ball_mem_nhds (0:ℝ) (half_pos hε)] with a ha ha'
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ha'
  have hu : EqOn (F.path (x,a • v)) (fun u ↦ scale a (γ (a*u))) (Ioo (-2) 2) := by
    apply unique isOpen_Ioo isPreconnected_Ioo (F.solves _ ha)
      (fun t ht ↦ (hs _ (short_time ha' ht)).rescale) (t:=0) (by constructor <;> norm_num)
    rw [F.initial _ ha,mul_zero,hγ];rfl
  have hw := hu (show (1:ℝ) ∈ Ioo (-2) 2 by constructor <;> norm_num)
  simp only [mul_one] at hw
  have hp := congrArg Prod.fst hw
  exact hp

theorem Family.vderiv (hx : (x,0) ∈ F.base) (v : E) :
    fderiv ℝ F.endPoint (x,0) (0,v)=v := by
  let q (a : ℝ) := (x,a • v)
  have hq : HasDerivAt q (0,v) 0 := (hasDerivAt_const _ _).prodMk
    (by simpa using (hasDerivAt_id' (0:ℝ)).smul_const v)
  have he : q 0=(x,0) := by simp [q]
  have hm := F.open_base.mem_nhds (show q 0 ∈ F.base by rwa [he])
  have hc := ((F.endPoint_smooth.contDiffAt hm).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hq
  rw [he] at hc
  exact hc.unique (F.radial hx v)

theorem Family.differential (hx : (x,0) ∈ F.base) (w : E × E) :
    fderiv ℝ F.endPoint (x,0) w=w.1+w.2 := by
  have hw : (w.1,(0:E))+(0,w.2)=w := by simp
  conv_lhs => rw [← hw,map_add,F.hderiv hx,F.vderiv hx]

end Spray

end ANNS.NormalGeometry
