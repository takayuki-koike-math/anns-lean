module

public import ANNS.ChapterI.WeakTestGraph

/-! # I.8.63. From the weak equation at −1 to graph norm density. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.GraphCore

open Filter Topology WithLp
open scoped InnerProductSpace ComplexConjugate
variable {V W H K : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The only Laplacian test in the abstract argument. -/
def NoDefect (j : V →ₗ[ℂ] H) (L : V → V) :=
  ∀ u : H,(∀ x,⟪j x+j (L x),u⟫_ℂ=0) → u=0

namespace Pair
variable (P : Pair V W H K)

theorem weak_orthogonal_zero (hd : DenseRange P.k) (c : V → V) (hc : ∀ x,P.a (c x)=0)
    (h : NoDefect P.j (fun x ↦ P.b (P.a x)+c x))
    {z : WithLp 2 (H × K)} (hz : z ∈ P.minimalᗮ)
    (hw : P.Weak z.ofLp.1 z.ofLp.2) : z=0 := by
  have ho (x : V) := (P.minimal.mem_orthogonal z).mp hz (P.testGraph x) (P.test_mem x)
  have hx (x : V) : ⟪P.j x,z.ofLp.1⟫_ℂ+⟪P.k (P.a x),z.ofLp.2⟫_ℂ=0 := by
    have ha := ho x
    rw [WithLp.prod_inner_apply] at ha
    exact ha
  have hu : z.ofLp.1=0 := by
    apply h
    intro x
    have hy := hx (c x)
    rw [hc,map_zero,inner_zero_left,add_zero] at hy
    rw [map_add,inner_add_left,inner_add_left,hy,add_zero,← hw]
    exact hx x
  have hv : z.ofLp.2=0 := by
    apply P.weak_unique hd hw
    intro y
    rw [hu,inner_zero_right,inner_zero_right]
  apply (prodContinuousLinearEquiv 2 ℂ H K).injective
  rw [map_zero]
  exact Prod.ext hu hv

variable [CompleteSpace H] [CompleteSpace K]

theorem weak_mem (hd : DenseRange P.k) (c : V → V) (hc : ∀ x,P.a (c x)=0)
    (h : NoDefect P.j (fun x ↦ P.b (P.a x)+c x))
    {u : H} {v : K} (hw : P.Weak u v) : toLp 2 (u,v) ∈ P.minimal := by
  let : CompleteSpace P.minimal := P.testGraph.range.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨w,hm,z,hz,he⟩ := P.minimal.exists_add_mem_mem_orthogonal (toLp 2 (u,v))
  have he' : (u,v)=w.ofLp+z.ofLp := congrArg (ofLp (p:=2)) he
  have hu : u=w.ofLp.1+z.ofLp.1 := congrArg Prod.fst he'
  have hv : v=w.ofLp.2+z.ofLp.2 := congrArg Prod.snd he'
  have h0 : z=0 := by
    apply P.weak_orthogonal_zero hd c hc h hz
    intro y
    have ha := hw y
    rw [hu,hv,inner_add_right,inner_add_right,P.minimal_weak hm y] at ha
    exact add_left_cancel ha
  rwa [he,h0,add_zero]

omit [CompleteSpace H] [CompleteSpace K] in
theorem approximate {u : H} {v : K} (hm : toLp 2 (u,v) ∈ P.minimal) :
    ∃ f : ℕ → V,Tendsto (fun i ↦ P.j (f i)) atTop (𝓝 u) ∧
      Tendsto (fun i ↦ P.k (P.a (f i))) atTop (𝓝 v) := by
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp
    (show toLp 2 (u,v) ∈ closure (range P.testGraph) from hm)
  choose f hf using hs
  have h := ((prodContinuousLinearEquiv 2 ℂ H K).continuous.tendsto _).comp ht
  rw [show s=P.testGraph ∘ f from funext (fun i ↦ (hf i).symm)] at h
  change Tendsto (fun i ↦ (P.j (f i),P.k (P.a (f i)))) atTop (𝓝 (u,v)) at h
  exact ⟨f,h.fst_nhds,h.snd_nhds⟩

end Pair

end ANNS.GraphCore
