module

public import ANNS.ChapterI.HilbertBasics
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # ANNS I.6.15–16: partially defined operators and their closures

The graph uses the Hilbert direct sum topology, which is identified with the
product topology. The sequential argument follows Appendix p. 824.
-/

@[expose] public section

open Set Topology Filter

namespace ANNS.Operator

/-- I.6.15: an operator includes its vector-subspace domain and a linear map on it. -/
abbrev Map (X Y : Type*) [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] :=
  X →ₗ.[ℂ] Y

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The operator graph in the Hilbert direct sum, with its square-sum norm. -/
def hilbertGraph (T : Map X Y) : Submodule ℂ (Hilbert.Sum X Y) :=
  T.graph.map (WithLp.prodContinuousLinearEquiv 2 ℂ X Y).symm.toLinearMap

/-- Passing to the square-sum norm does not change closedness of the graph. -/
theorem isClosed_hilbertGraph_iff (T : Map X Y) :
    IsClosed (hilbertGraph T : Set (Hilbert.Sum X Y)) ↔ T.IsClosed := by
  change IsClosed ((WithLp.prodContinuousLinearEquiv 2 ℂ X Y).symm '' (T.graph : Set (X × Y))) ↔ _
  exact (WithLp.prodContinuousLinearEquiv 2 ℂ X Y).symm.toHomeomorph.isClosed_image

/-- The graph closure is a graph iff its fiber above zero is trivial. -/
theorem isClosable_iff_zero_fiber (T : Map X Y) :
    T.IsClosable ↔ ∀ y, (0, y) ∈ T.graph.topologicalClosure → y = 0 := by
  constructor
  · rintro ⟨U, hU⟩ y hy
    rw [hU] at hy
    exact U.graph_fst_eq_zero_snd hy rfl
  · intro h
    refine ⟨T.graph.topologicalClosure.toLinearPMap, ?_⟩
    symm
    apply Submodule.toLinearPMap_graph_eq
    rintro ⟨x, y⟩ hxy hx
    exact h y (by simpa [show x = 0 from hx] using hxy)

/-- The closure of a densely defined restriction of a continuous map is its full graph. -/
theorem closure_graph_of_dense_extension (T : Map X Y) (hd : Dense (T.domain : Set X))
    (F : X →L[ℂ] Y) (hF : ∀ x : T.domain, F x.val = T x) :
    T.graph.topologicalClosure = (F.toLinearMap.toPMap ⊤).graph := by
  let U := F.toLinearMap.toPMap ⊤
  have hU (p : X × Y) : p ∈ U.graph ↔ F p.1 = p.2 := by
    rw [U.mem_graph_iff]
    constructor
    · rintro ⟨x, hx, hy⟩
      exact hx ▸ hy
    · intro h
      exact ⟨⟨p.1, Submodule.mem_top⟩, rfl, h⟩
  have hc : IsClosed (U.graph : Set (X × Y)) := by
    have heq : (U.graph : Set (X × Y)) = {p | F p.1 = p.2} := Set.ext hU
    rw [heq]
    exact isClosed_eq (F.continuous.comp continuous_fst) continuous_snd
  apply le_antisymm
  · exact closure_minimal (fun p hp ↦ by
      obtain ⟨x, hx, hy⟩ := T.mem_graph_iff.mp hp
      exact (hU p).mpr (hx ▸ (hF x).trans hy)) hc
  · intro p hp
    have hFp := (hU p).mp hp
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hd p.1)
    have hg : Tendsto (fun n ↦ (u n, F (u n))) atTop (𝓝 p) := by
      have ht := hlim.prodMk_nhds (F.continuous.continuousAt.tendsto.comp hlim)
      simpa only [Function.comp_def, hFp, Prod.mk.eta] using ht
    apply mem_closure_of_tendsto hg
    exact Eventually.of_forall fun n ↦ (T.mem_graph_iff).mpr
      ⟨⟨u n, hu n⟩, rfl, (hF ⟨u n, hu n⟩).symm⟩

end ANNS.Operator

namespace ANNS.ChapterI

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- I.6.15: membership in the range of a partially defined operator. -/
theorem definition_6_15_range (T : Operator.Map X Y) (y : Y) :
    y ∈ T.toFun.range ↔ ∃ x : T.domain, T x = y := Iff.rfl

/-- I.6.15: the kernel as a subspace of the ambient source. -/
theorem definition_6_15_kernel (T : Operator.Map X Y) (x : X) :
    x ∈ T.ker ↔ ∃ y : T.domain, x = y.val ∧ T y = 0 := LinearPMap.mem_ker_iff

/-- I.6.15: the graph includes exactly the pairs given by evaluation on the domain. -/
theorem definition_6_15_graph (T : Operator.Map X Y) (p : X × Y) :
    p ∈ T.graph ↔ ∃ x : T.domain, x.val = p.1 ∧ T x = p.2 := T.mem_graph_iff

/-- I.6.16(i): the sequential zero-limit criterion for closability. -/
theorem mini_6_16_i (T : Operator.Map X Y) :
    T.IsClosable ↔ ∀ (u : ℕ → T.domain) (y : Y),
      Tendsto (fun n ↦ (u n).val) atTop (𝓝 0) →
      Tendsto (fun n ↦ T (u n)) atTop (𝓝 y) → y = 0 := by
  rw [Operator.isClosable_iff_zero_fiber]
  constructor
  · intro h u y hu hTu
    apply h y
    exact mem_closure_of_tendsto (hu.prodMk_nhds hTu)
      (Eventually.of_forall fun n ↦ T.mem_graph (u n))
  · intro h y hy
    obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.mp hy
    choose u hu hTu using fun n ↦ T.mem_graph_iff.mp (hp n)
    exact h u y
      (by simpa only [Function.comp_def, hu] using (continuous_fst.tendsto (0, y)).comp ht)
      (by simpa only [Function.comp_def, hTu] using (continuous_snd.tendsto (0, y)).comp ht)

/-- I.6.16(ii): boundedness and density give a unique continuous extension, and its graph
is exactly the closure of the original graph. Only the target needs completeness. -/
theorem mini_6_16_ii [CompleteSpace Y] (T : Operator.Map X Y)
    (hd : Dense (T.domain : Set X))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : T.domain, ‖T x‖ ≤ C * ‖x.val‖) :
    T.IsClosable ∧ ∃! F : X →L[ℂ] Y,
      (∀ x : T.domain, F x.val = T x) ∧ T.closure = F.toLinearMap.toPMap ⊤ := by
  obtain ⟨C, _, hC⟩ := hb
  let f : T.domain →L[ℂ] Y := T.toFun.mkContinuous C hC
  let F := f.extend T.domain.subtypeL
  have hF (x : T.domain) : F x.val = T x :=
    f.extend_eq hd.denseRange_subtypeVal isUniformEmbedding_subtypeVal.isUniformInducing x
  have hg := Operator.closure_graph_of_dense_extension T hd F hF
  have hc : T.IsClosable := ⟨F.toLinearMap.toPMap ⊤, hg⟩
  refine ⟨hc, F, ⟨hF, ?_⟩, ?_⟩
  · apply LinearPMap.eq_of_eq_graph
    rw [← hc.graph_closure_eq_closure_graph, hg]
  · intro G hG
    apply ContinuousLinearMap.ext
    intro x
    exact (closure_minimal (fun z hz ↦ (hG.1 ⟨z, hz⟩).trans (hF ⟨z, hz⟩).symm)
      (isClosed_eq G.continuous F.continuous)) (hd x)

end ANNS.ChapterI
