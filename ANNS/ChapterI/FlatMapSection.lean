module

public import ANNS.ChapterI.FlatAlong
public import ANNS.ChapterI.LinearOpenPush
public import ANNS.ChapterI.OpenChartPreimageHomeomorph

/-! # I.8.42. Restriction to sections of the projection and inverse transports. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.FlatMaps

open CousinData
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {ι κ M N G : Type*} [TopologicalSpace M] [TopologicalSpace N] [Group G] [TopologicalSpace G]
    {c : Cocycle ι M G} {d : Cocycle κ N G} {f : N → M}


variable (P : Along c d f) {s : M → N}

theorem reverse_change (hs : RightInverse s f)
    (i : ι) (j : κ) (x : M) (hi : x ∈ c.U i) (hj : s x ∈ d.U j) :
    change d c s (fun y ↦ (P.val (s y))⁻¹) j i x =
      (change c d f P.val i j (s x))⁻¹ := by
  unfold change
  have h : c.transition (c.cover (f (s x))).choose i (f (s x))=c.transition (c.cover x).choose i x :=
    congrArg (fun z ↦ c.transition (c.cover z).choose i z) (hs x)
  erw [h,mul_inv_rev,mul_inv_rev,d.transition_inverse j _ hj (d.cover (s x)).choose_spec,
    c.transition_inverse (c.cover x).choose i (c.cover x).choose_spec hi,mul_assoc]

def reverse (hs : RightInverse s f) (hc : Continuous s) : Along d c s where
  val x := (P.val (s x))⁻¹
  parallel j i x hj hi := by
    rw [reverse_change P hs i j x hi hj]
    filter_upwards [(c.isOpen_U i).eventually_mem hi,(hc.tendsto x).eventually
      ((d.isOpen_U j).eventually_mem hj),(hc.tendsto x).eventually
      (P.parallel i j (s x) (by rwa [hs x]) hj)] with y h₁ h₂ he
    rw [reverse_change P hs i j y h₁ h₂,he]

open LinearOpenPresheaf

def projection (T M : Type*) [TopologicalSpace T] [TopologicalSpace M] : C(T × M,M) :=
  ⟨Prod.snd,continuous_snd⟩

def preProduct (T : Type*) [TopologicalSpace T] (U : Opens M) :
    ↥(pre (projection T M) U) ≃ₜ (T × ↥U) where
  toFun z := (z.val.1,⟨z.val.2,z.property⟩)
  invFun z := ⟨(z.1,z.2.val),z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal.fst.prodMk (continuous_subtypeVal.snd.subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

theorem contractible_patch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] (x : M) : ∃ U : Opens M,x ∈ U ∧ ContractibleSpace U := by
  let a := chartAt E x
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (a.open_target.mem_nhds
    (a.map_source (mem_chart_source E x)))
  let V : Opens E := ⟨Metric.ball (a x) ε,Metric.isOpen_ball⟩
  let : ContractibleSpace V := (convex_ball (a x) ε).contractibleSpace
    (Metric.nonempty_ball.mpr hε)
  exact ⟨OpenChartDomains.preimage a V,⟨mem_chart_source E x,Metric.mem_ball_self hε⟩,
    OpenChartDomains.preimage_contractible a V h⟩

end ANNS.FlatMaps
