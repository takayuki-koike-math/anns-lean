module

public import ANNS.ChapterI.SmoothBundleTransitionBounds
public import ANNS.ChapterI.SmoothBundleFiniteSeminorms

/-! # Bounds on every chart compact by the finite compact pieces of the support -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open SmoothFunctions SmoothPartials

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B) {K : Set M}
    (P : FiniteCompactPieces (fun j ↦ (C.chart j).source) K)

def pieceOverlap (j : C.Index) (S : Set E) (k : P.Index) : Set E :=
  C.chart j '' ((C.chart j).symm '' S ∩ P.piece k)

omit [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem pieceOverlap_subset (j : C.Index) {S : Set E} (hST : S ⊆ (C.chart j).target) (k : P.Index) :
    C.pieceOverlap P j S k ⊆ (C.mixedTransition C j (P.chart k)).source := by
  rintro y ⟨x,⟨⟨z,hz,rfl⟩,hk⟩,rfl⟩
  have hzT := hST hz
  refine ⟨(C.chart j).map_source ((C.chart j).map_target hzT),?_⟩
  change (C.chart j).symm (C.chart j ((C.chart j).symm z)) ∈ (C.chart (P.chart k)).source
  rw [(C.chart j).left_inv ((C.chart j).map_target hzT)]
  exact (P.subset k hk).2

omit [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem mem_pieceOverlap (j : C.Index) {S : Set E} (hST : S ⊆ (C.chart j).target)
    {y : E} (hy : y ∈ S) (k : P.Index) (hk : (C.chart j).symm y ∈ P.piece k) :
    y ∈ C.pieceOverlap P j S k :=
  ⟨(C.chart j).symm y,⟨⟨y,hy,rfl⟩,hk⟩,(C.chart j).right_inv (hST hy)⟩

omit [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem pieceOverlap_compact [T2Space M] (j : C.Index) {S : Set E}
    (hS : IsCompact S) (hST : S ⊆ (C.chart j).target) (k : P.Index) :
    IsCompact (C.pieceOverlap P j S k) := by
  have hbase := hS.image_of_continuousOn ((C.chart j).continuousOn_symm.mono hST)
  apply (hbase.inter_right (P.compact k).isClosed).image_of_continuousOn
  apply (C.chart j).continuousOn.mono
  rintro x ⟨⟨y,hy,rfl⟩,_⟩
  exact (C.chart j).map_target (hST hy)

omit P in
theorem coordinate_iteratedFDeriv_zero_of_notMem (hK : IsClosed K)
    (f : C.supported K) (j : C.Index) (i : Fin r) {x : E}
    (hx : x ∈ (C.chart j).target) (hxK : (C.chart j).symm x ∉ K) (n : ℕ) :
    iteratedFDeriv ℝ n (f.val.val j i).val x=0 := by
  have hn : ∀ᶠ y in 𝓝 x,(C.chart j).symm y ∉ K :=
    ((C.chart j).continuousOn_symm.continuousAt ((C.chart j).open_target.mem_nhds hx)).tendsto
      (hK.isOpen_compl.mem_nhds hxK)
  have he : (f.val.val j i).val =ᶠ[𝓝 x] (0 : E → ℂ) := by
    filter_upwards [hn,(C.chart j).open_target.mem_nhds hx] with y hyK hy
    have hzero := f.property ((C.chart j).symm y) hyK
    change C.glue f.val ((C.chart j).symm y)=0 at hzero
    have hh := C.coordinate_glue f.val j hy
    rw [hzero,map_zero] at hh
    exact (congrFun hh i).symm
  simpa only [iteratedFDeriv_zero,Pi.zero_apply] using (he.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds

variable [T2Space M] [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E)

theorem partial_bound_by_finite_pieces (hK : IsClosed K) (j : C.Index) (i : Fin r)
    {S : Set E} (hS : IsCompact S) (hST : S ⊆ (C.chart j).target) (n : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ (f : C.supported K),∀ x ∈ S,∀ α : MultiIndex d n,
      ‖coordinatePartial b α (f.val.val j i).val x‖ ≤ c * C.supportedFiniteCMseminorm P b n f := by
  have hb (k : P.Index) := C.coordinate_partial_transition_bound b j (P.chart k) i
    (C.pieceOverlap_compact P j hS hST k) (C.pieceOverlap_subset P j hST k) n
  choose c hc hbound using hb
  refine ⟨∑ k,c k,Finset.sum_nonneg (fun k _ ↦ hc k),?_⟩
  intro f x hx α
  by_cases hxK : (C.chart j).symm x ∈ K
  · obtain ⟨k,hk⟩ := mem_iUnion.mp (P.covers hxK)
    have hpiece : C.mixedTransition C j (P.chart k) x ∈ C.coordinatePiece P k :=
      ⟨(C.chart j).symm x,hk,rfl⟩
    have hh := hbound k f.val x (C.mem_pieceOverlap P j hST hx k hk)
      (C.supportedFiniteCMseminorm P b n f) (apply_nonneg _ _)
      (fun a q hq β ↦ C.partial_le_finiteCMseminorm P b f.val n q hq k a
        ⟨_,hpiece⟩ β) α
    exact hh.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k _ ↦ hc k) (Finset.mem_univ k)) (apply_nonneg _ _))
  · rw [partial_eq_iteratedFDeriv b (C.chart j).open_target (f.val.val j i).property.1 α (hST hx),
      C.coordinate_iteratedFDeriv_zero_of_notMem hK f j i (hST hx) hxK n]
    simp only [zero_apply,norm_zero]
    exact mul_nonneg (Finset.sum_nonneg (fun k _ ↦ hc k)) (apply_nonneg _ _)

end ANNS.SmoothBundle.CoordinateCover
