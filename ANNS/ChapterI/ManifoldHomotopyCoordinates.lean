module

public import ANNS.ChapterI.ManifoldTargetHomotopy
public import ANNS.ChapterI.ChartScalarReconstruction

/-! # The time-contraction integrand in manifold source coordinates

The source coordinate change is independent of time. Its tangent map
therefore preserves the time vector and transforms the remaining vectors
by the inverse chart derivative, as proved by the manifold chain rule.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
open Set Function Bundle
open scoped ContDiff Manifold Topology

namespace ANNS.ManifoldHomotopy
open ManifoldExteriorDerivative FormHomotopy

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] {p : ℕ}

def sourceLift (c : OpenPartialHomeomorph N V) : ℝ × V → ℝ × N := Prod.map id c.symm

theorem sourceLift_smooth (c : OpenPartialHomeomorph N V)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N) :
    ContMDiffOn 𝓘(ℝ,ℝ × V) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) ∞ (sourceLift c) (univ ×ˢ c.target) := by
  have hs : ContMDiffOn 𝓘(ℝ,ℝ × V) 𝓘(ℝ,V) ∞ (fun z : ℝ × V ↦ c.symm z.2)
      (univ ×ˢ c.target) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hc).comp contDiffOn_snd.contMDiffOn (fun _ hz ↦ hz.2)
  exact contDiffOn_fst.contMDiffOn.prodMk hs

theorem sourceLift_mfderiv (c : OpenPartialHomeomorph N V)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N) (t : ℝ) {y : V} (hy : y ∈ c.target) :
    mfderiv 𝓘(ℝ,ℝ × V) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) (sourceLift c) (t,y)=
      (ContinuousLinearMap.id ℝ ℝ).prodMap (ChartTangentMaps.inverseTangent c y) := by
  have hf : MDifferentiableAt 𝓘(ℝ,ℝ × V) 𝓘(ℝ,ℝ) Prod.fst (t,y) :=
    (ContinuousLinearMap.fst ℝ ℝ V).differentiableAt.mdifferentiableAt
  have hg : MDifferentiableAt 𝓘(ℝ,ℝ × V) 𝓘(ℝ,V) Prod.snd (t,y) :=
    (ContinuousLinearMap.snd ℝ ℝ V).differentiableAt.mdifferentiableAt
  have hi := (ChartTangentMaps.chart_mdifferentiable c hc).mdifferentiableAt_symm hy
  have hfst : mfderiv 𝓘(ℝ,ℝ × V) 𝓘(ℝ,ℝ) Prod.fst (t,y)=ContinuousLinearMap.fst ℝ ℝ V := by
    ext v
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ V) (t,y) v=v.1
    rw [(ContinuousLinearMap.fst ℝ ℝ V).fderiv]
    rfl
  have hsnd : mfderiv 𝓘(ℝ,ℝ × V) 𝓘(ℝ,V) Prod.snd (t,y)=ContinuousLinearMap.snd ℝ ℝ V := by
    ext v
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ V) (t,y) v=v.2
    rw [(ContinuousLinearMap.snd ℝ ℝ V).fderiv]
    rfl
  have hd := mfderiv_prodMk hf (hi.comp (t,y) hg)
  rw [mfderiv_comp (t,y) hi hg,hfst,hsnd] at hd
  exact hd

def integrand (H : ℝ × N → M) (η : Section (E := E) (M := M) (p+1)) (x : N) (t : ℝ) :
    V [⋀^Fin p]→L[ℝ] ℂ :=
  timeContraction (E := V) ((η (H (t,x))).compContinuousLinearMap
    (mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) H (t,x)))

theorem integrand_coordinate (H : ℝ × N → M) (η : Section (E := E) (M := M) (p+1))
    (c : OpenPartialHomeomorph N V) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N)
    (t : ℝ) {y : V} (hy : y ∈ c.target)
    (hH : MDifferentiableAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) H (t,c.symm y)) :
    timeContraction (pullback (H ∘ sourceLift c) η (t,y))=
      (integrand (V := V) H η (c.symm y) t).compContinuousLinearMap (ChartTangentMaps.inverseTangent c y) := by
  have hL := ((sourceLift_smooth c hc).contMDiffAt (x := (t,y))
    ((isOpen_univ.prod c.open_target).mem_nhds ⟨mem_univ t,hy⟩)).mdifferentiableAt (by simp)
  unfold pullback
  rw [mfderiv_comp (t,y) hH hL,sourceLift_mfderiv c hc t hy]
  ext v
  change η (H (t,c.symm y)) (fun i ↦ mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) H (t,c.symm y)
    (((ContinuousLinearMap.id ℝ ℝ).prodMap (ChartTangentMaps.inverseTangent c y))
      (Matrix.vecCons (1,0) (fun j ↦ (0,v j)) i)))=
    η (H (t,c.symm y)) (fun i ↦ mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) H (t,c.symm y)
      (Matrix.vecCons (1,0) (fun j ↦ (0,ChartTangentMaps.inverseTangent c y (v j))) i))
  congr 1
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · rfl

end ANNS.ManifoldHomotopy
