module

public import ANNS.ChapterI.SmoothLinearChartChange

/-! # Mini-Exercise I.8.1. Projection charts with a fixed model for the kernel -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothSlices

abbrev FiberModel (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ

structure Projection (E F : Type*) {M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] (f : M → N) (p : M) where
  box : OpenPartialHomeomorph M (F × FiberModel E F)
  mem : p ∈ box.source
  center : box p=0
  maps : MapsTo f box.source (chartAt F (f p)).source
  smooth : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × FiberModel E F) ∞ box box.source
  inverse : ContMDiffOn 𝓘(ℝ,F × FiberModel E F) 𝓘(ℝ,E) ∞ box.symm box.target
  proj : ∀ z ∈ box.source, (box z).1=chartAt F (f p) (f z) - chartAt F (f p) (f p)
  model : (F × FiberModel E F) ≃L[ℝ] E

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    {f : M → N}

theorem projection_exists (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (p : M)
    (hp : Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p)) :
    Nonempty (Projection E F f p) := by
  let := FiniteDimensional.completeSpace ℝ E
  let L := fderiv ℝ (ManifoldRegularPoint.expression (E := E) (F := F) f p) (chartAt E p p)
  have hs : L.range=⊤ := LinearMap.range_eq_top.mpr
    (ManifoldRegularPoint.expression_derivative_surjective hf p hp)
  have hr := L.toLinearMap.finrank_range_add_finrank_ker
  change Module.finrank ℝ L.range+Module.finrank ℝ L.ker=Module.finrank ℝ E at hr
  rw [hs,finrank_top] at hr
  have hk : Module.finrank ℝ L.ker=Module.finrank ℝ (FiberModel E F) := by
    unfold FiberModel
    rw [Module.finrank_pi,Fintype.card_fin]
    omega
  let B : (F × L.ker) ≃L[ℝ] (F × FiberModel E F) :=
    (ContinuousLinearEquiv.refl ℝ F).prodCongr (ContinuousLinearEquiv.ofFinrankEq hk)
  obtain ⟨A,hm,h₀,hmap,ha,hi,hp'⟩ := ManifoldRegularPoint.exists_normal_coordinates hf p hp
  obtain ⟨hb,hbi⟩ := linear_chart ha hi B
  refine ⟨⟨A.transHomeomorph B.toHomeomorph,hm,?_,hmap,hb,hbi,hp',?_⟩⟩
  · change B (A p)=0
    rw [h₀,map_zero]
  · exact ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_prod,← hk,hr])

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M]
    [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem Projection.level {p : M} (P : Projection E F f p) (x : M) (hx : x ∈ P.box.source) :
    f x=f p ↔ (P.box x).1=0 := by
  rw [P.proj x hx,sub_eq_zero]
  exact ⟨congrArg (chartAt F (f p)),
    (chartAt F (f p)).injOn (P.maps hx) (mem_chart_source F (f p))⟩

end ANNS.SmoothSlices
