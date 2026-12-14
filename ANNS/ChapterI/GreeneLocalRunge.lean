module

public import ANNS.ChapterI.GreeneGerms

/-! # Local scalar solutions and compact approximation imply global separation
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

namespace ANNS.GreeneWu
open Module

open EllipticLocal CoordinatePDE

variable {n m : ℕ} {U K : Set (Chart n)} {A : Coefficients n 1 m}
variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}
variable {φ : Chart n → M}

variable [ChartedSpace (Chart n) M]

namespace EllipticKernel
variable (P : EllipticKernel H n m)
variable {P} [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]

open Metric

omit [T2Space M] [PreconnectedSpace M] [NoncompactSpace M] in
theorem chart_rank (hn : 2 ≤ n) : 1 < Module.rank ℝ (Chart n) :=
  Module.one_lt_rank_of_one_lt_finrank (by simpa [Chart] using (show 1 < n from hn))

theorem Runge.point [NormalSpace M] (hr : P.Runge) (hn : 2 ≤ n) (x y : M) (hxy : x ≠ y) :
    ∃ f : H,f.val x ≠ f.val y := by
  have hh : NoHoles ({x} ∪ {y} : Set M) := by
    rw [singleton_union]
    exact noHoles_pair (chart_rank hn) x y hxy
  obtain ⟨f,hf,hf'⟩ := hr.two_constants isCompact_singleton isCompact_singleton
    (by simpa using hxy) hh 1 one_pos
  exact ⟨f,ne_of_lt (((abs_lt.mp (hf x rfl)).2).trans_le (hf' y rfl))⟩

theorem Runge.local_approx (hr : P.Runge) (hl : P.LocalDirections) (hn : 2 ≤ n)
    (a : M) (x : Chart n) (hx : x ∈ (chartAt (Chart n) a).target)
    (v : Chart n) (hv : v ≠ 0) :
    LocalApprox H (chartAt (Chart n) a).symm (chartAt (Chart n) a).target x v := by
  let e := chartAt (Chart n) a
  obtain ⟨V,ho,hx',ht,u,hu,hd⟩ := hl a x hx v hv
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx')
  obtain ⟨r,h₁,h₂⟩ := exists_between hR
  let L := closedBall x r
  have hs : L ⊆ V := (closedBall_subset_ball h₂).trans hb
  have hc := isCompact_closedBall x r
  refine ⟨L,hc,hs.trans ht,ball_subset_interior_closedBall (mem_ball_self h₁),
    u,hu.1.continuousOn.mono hs,hd,?_⟩
  intro ε hε
  have hh : NoHoles (e.symm '' L) := by
    simpa only [empty_union] using noHoles_empty.add_disc (chart_rank hn) e.symm x h₁.le h₂
      (hb.trans ht) (by simp)
  have hcc := hc.image_of_continuousOn (e.continuousOn_symm.mono (hs.trans ht))
  have hg : ∀ z ∈ e.symm '' L,P.Germ (u ∘ e) z := by
    rintro _ ⟨y,hy,rfl⟩
    refine Or.inr ⟨a,e.map_target (ht (hs hy)),V,ho,?_,ht,u,hu,?_⟩
    · change e (e.symm y) ∈ V
      rw [e.right_inv (ht (hs hy))]
      exact hs hy
    · intro z hz
      exact congrArg u (e.right_inv (ht hz))
  obtain ⟨f,hf⟩ := hr _ hcc hh _ hg ε hε
  refine ⟨f,fun y hy ↦ ?_⟩
  have hf' := hf _ (mem_image_of_mem e.symm hy)
  rwa [Function.comp_apply,e.right_inv (ht (hs hy))] at hf'

end EllipticKernel

end ANNS.GreeneWu
