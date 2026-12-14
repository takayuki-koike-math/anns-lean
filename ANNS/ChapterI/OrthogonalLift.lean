module

public import ANNS.ChapterI.MetricBundleFrames

/-! # I.8.5. Coordinate transport and intrinsic uniqueness of orthogonal lifts -/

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
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : X → Type*} [∀ x,AddCommGroup (W x)] [∀ x,TopologicalSpace (W x)]
    [∀ x,Module ℝ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℝ G W]

def homAt (F G : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
    (b : (x : X) → V x →L[ℝ] W x) (p x : X) : F →L[ℝ] G :=
  ContinuousLinearMap.inCoordinates F V G W p x p x (b x)

variable {p x : X} (b : (x : X) → V x →L[ℝ] W x)

theorem homAt_eval (u : F) : homAt F G b p x u=
    (trivializationAt G W p).continuousLinearMapAt ℝ x (b x ((trivializationAt F V p).symmL ℝ x u)) :=
  rfl

theorem homAt_onto (hb : Surjective (b x))
    (hx : x ∈ (trivializationAt F V p).baseSet) (hy : x ∈ (trivializationAt G W p).baseSet) :
    Surjective (homAt F G b p x) := by
  intro w
  obtain ⟨v,hv⟩ := hb ((trivializationAt G W p).symmL ℝ x w)
  refine ⟨(trivializationAt F V p).continuousLinearMapAt ℝ x v,?_⟩
  rw [homAt_eval,(trivializationAt F V p).symmL_continuousLinearMapAt hx,hv,
    (trivializationAt G W p).continuousLinearMapAt_symmL hy]

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

def OrthogonalLift (b : V x →L[ℝ] W x) (g : Bilinear V x) (w : W x) (v : V x) : Prop :=
  b v=w ∧ ∀ u, b u=0 → g v u=0

omit [TopologicalSpace X] in
theorem lift_unique {g : Bilinear V x} (hg : Good g) {w : W x} {u v : V x}
    (hu : OrthogonalLift (b x) g w u) (hv : OrthogonalLift (b x) g w v) : u=v := by
  by_contra hn
  have hz : b x (u-v)=0 := by rw [map_sub,hu.1,hv.1,sub_self]
  have hp := hg.2 _ (sub_ne_zero.mpr hn)
  rw [map_sub g,sub_apply,hu.2 _ hz,hv.2 _ hz,sub_self] at hp
  exact (lt_irrefl (0:ℝ)) hp

end ANNS.OrthogonalSplitting
