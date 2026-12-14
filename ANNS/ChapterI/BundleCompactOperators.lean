module

public import ANNS.ChapterI.BundleChartCompactValues

/-! # Compact-valued linear operators on smooth bundle sections

For a linear map into continuous functions on a compact space, continuous
point evaluations imply continuity in the uniform norm by the proved Fréchet
closed graph theorem. The values must already be genuine continuous functions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle Topology TopologicalSpace
open scoped Manifold

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem continuous_compactOperator (L : C.compatible →ₗ[ℂ] C(X,ℂ))
    (hL : ∀ x,Continuous (fun f ↦ L f x)) : Continuous L := by
  apply FrechetClosedGraph.continuous_of_graph_closed (L.restrictScalars ℝ)
  have hc : IsClosed {p : C.compatible × C(X,ℂ) | ∀ x,p.2 x=L p.1 x} := by
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq
      ((show Continuous (fun f : C(X,ℂ) ↦ f x) from continuous_eval_const x).comp continuous_snd)
      ((hL x).comp continuous_fst)
  convert hc using 1
  ext p
  change p.2=L p.1 ↔ ∀ x,p.2 x=L p.1 x
  exact ⟨fun h x ↦ congrArg (fun f : C(X,ℂ) ↦ f x) h,ContinuousMap.ext⟩

end ANNS.SmoothBundle.CoordinateCover
