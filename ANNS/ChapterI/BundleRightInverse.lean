module

public import ANNS.ChapterI.OrthogonalLift

/-! # I.8.5. The intrinsic lift computed in any simultaneous trivialization -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.OrthogonalSplitting

open Bundle
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536

variable {X : Type*} [TopologicalSpace X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : X → Type*} [∀ x,AddCommGroup (V x)] [∀ x,TopologicalSpace (V x)]
    [∀ x,Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : X → Type*} [∀ x,AddCommGroup (W x)] [∀ x,TopologicalSpace (W x)]
    [∀ x,Module ℝ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℝ G W]

variable (g : (x : X) → Bilinear V x) (b : (x : X) → V x →L[ℝ] W x)

def liftAt (F G : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W] (p x : X) :
    W x →L[ℝ] V x :=
  ((trivializationAt F V p).symmL ℝ x).comp
    ((sectionMap (matrixAt F g p x) (homAt F G b p x)).comp
      ((trivializationAt G W p).continuousLinearMapAt ℝ x))

variable {p x : X}
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem liftAt_spec (hg : Good (g x)) (hb : Surjective (b x))
    (hx : x ∈ (trivializationAt F V p).baseSet) (hy : x ∈ (trivializationAt G W p).baseSet)
    (w : W x) : OrthogonalLift (b x) (g x) w (liftAt g b F G p x w) := by
  let Wp := trivializationAt G W p
  let Vp := trivializationAt F V p
  let q := Wp.continuousLinearMapAt ℝ x w
  let d := sectionMap (matrixAt F g p x) (homAt F G b p x) q
  have hp := matrixAt_positive hg hx
  have hs := homAt_onto b hb hx hy
  constructor
  · have he := right_inverse hp hs q
    rw [homAt_eval] at he
    change b x (Vp.symmL ℝ x d)=w
    have hq : Wp.continuousLinearMapAt ℝ x (b x (Vp.symmL ℝ x d))=q := he
    rw [← Wp.symmL_continuousLinearMapAt (R:=ℝ) hy (b x _),hq]
    exact Wp.symmL_continuousLinearMapAt hy _
  · intro v hv
    have hu : homAt F G b p x (Vp.continuousLinearMapAt ℝ x v)=0 := by
      rw [homAt_eval,Vp.symmL_continuousLinearMapAt hx,hv,map_zero]
    have he := orthogonal hp hu q
    rw [matrixAt_eval g hx,Vp.symmL_continuousLinearMapAt hx] at he
    exact he

theorem lift_coordinates (hg : Good (g x)) (hb : Surjective (b x))
    (hx : x ∈ (trivializationAt F V p).baseSet) (hy : x ∈ (trivializationAt G W p).baseSet) :
    homAt G F (fun a ↦ liftAt g b F G a a) p x =
    sectionMap (matrixAt F g p x) (homAt F G b p x) := by
  have hh : liftAt g b F G x x=liftAt g b F G p x := by
    apply ContinuousLinearMap.ext
    intro w
    exact lift_unique b hg
      (liftAt_spec g b hg hb (FiberBundle.mem_baseSet_trivializationAt F V x)
        (FiberBundle.mem_baseSet_trivializationAt G W x) w)
      (liftAt_spec g b hg hb hx hy w)
  apply ContinuousLinearMap.ext
  intro w
  rw [homAt_eval,hh]
  simp only [liftAt,ContinuousLinearMap.comp_apply,
    (trivializationAt F V p).continuousLinearMapAt_symmL hx,
    (trivializationAt G W p).continuousLinearMapAt_symmL hy]

end ANNS.OrthogonalSplitting
