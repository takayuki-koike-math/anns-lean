module

public import ANNS.ChapterI.OrthogonalMapSmooth
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # I.8.5. Metric coefficients in actual bundle frames -/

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

abbrev Bilinear (V : X → Type*) [∀ x,AddCommGroup (V x)] [∀ x,TopologicalSpace (V x)]
    [∀ x,Module ℝ (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    (x : X) := V x →L[ℝ] V x →L[ℝ] Trivial X ℝ x

def Good {x : X} (g : Bilinear V x) : Prop :=
  (∀ u v,g u v=g v u) ∧ ∀ v,v≠0 → 0<g v v

def matrixAt (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    (g : (x : X) → Bilinear V x) (p x : X) : Form F :=
  ContinuousLinearMap.inCoordinates F V (Dual F) (fun x ↦ V x →L[ℝ] Trivial X ℝ x) p x p x (g x)

variable {p x : X}

theorem matrixAt_eval (g : (x : X) → Bilinear V x) (hx : x ∈ (trivializationAt F V p).baseSet)
    (u v : F) :
    matrixAt F g p x u v=g x ((trivializationAt F V p).symmL ℝ x u)
      ((trivializationAt F V p).symmL ℝ x v) := by
  rw [matrixAt,inCoordinates_apply_eq₂ hx hx (mem_univ x)]
  simp only [Trivial.fiberBundle_trivializationAt',Trivial.linearMapAt_trivialization,
    LinearMap.id_apply,(trivializationAt F V p).symmL_apply (R:=ℝ) hx]

theorem matrixAt_positive {g : (x : X) → Bilinear V x} (hg : Good (g x))
    (hx : x ∈ (trivializationAt F V p).baseSet) : Positive (matrixAt F g p x) := by
  constructor
  · intro u v
    rw [matrixAt_eval g hx,matrixAt_eval g hx]
    exact hg.1 _ _
  · intro v hv
    rw [matrixAt_eval g hx]
    apply hg.2
    intro h
    rw [← (trivializationAt F V p).continuousLinearMapAt_symmL (R:=ℝ) hx v,h,map_zero] at hv
    exact hv rfl

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H X]


abbrev Metric (H F : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : X → Type*)
    [∀ x,AddCommGroup (V x)] [∀ x,TopologicalSpace (V x)] [∀ x,Module ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] :=
  ContMDiffRiemannianMetric 𝓘(ℝ,H) ∞ F V

theorem metric_good (g : Metric H F V) (x : X) : Good (g.inner x) :=
  ⟨g.symm x,g.pos x⟩

theorem metric_smooth (g : Metric H F V) (p : X) :
    ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,Form F) ∞ (matrixAt F g.inner p) p := by
  have h := g.contMDiff p
  rw [contMDiffAt_hom_bundle] at h
  exact h.2

end ANNS.OrthogonalSplitting
