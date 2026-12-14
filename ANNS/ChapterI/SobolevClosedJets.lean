module

public import ANNS.ChapterI.SobolevWeakJets
public import ANNS.ChapterI.WeakDerivativeOperators

/-! # The completed jet operator has exactly the closed smooth graph

The domain is the actual image of W^{k,2} in its order-zero Hilbert space.
The graph norm recovers the constructed Sobolev norm isometrically. Its
graph is the closure of the graph on smooth sections, and every coordinate
lies in the maximal L² weak-derivative graph already constructed separately.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle MeasureTheory Topology
open scoped ContDiff Manifold SchwartzMap

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothPartials ANNS.SmoothFields

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

def sobolevGraphEmbedding (k : ℕ) :
    C.SobolevSpace P k →ₗᵢ[ℂ] (C.SobolevSpace P 0 × C.SobolevJetSpace P k) where
  toLinearMap := ((C.sobolevToL2 P k).prod (C.sobolevCompletedJet P k).toContinuousLinearMap).toLinearMap
  norm_map' f := by
    change max ‖C.sobolevToL2 P k f‖ ‖C.sobolevCompletedJet P k f‖=‖f‖
    rw [(C.sobolevCompletedJet P k).norm_map]
    exact max_eq_right (C.sobolevToL2_norm_le P k f)

def sobolevJetOperator (k : ℕ) : Operator.Map (C.SobolevSpace P 0) (C.SobolevJetSpace P k) :=
  (C.sobolevGraphEmbedding P k).toLinearMap.range.toLinearPMap

theorem sobolevJetOperator_graph (k : ℕ) :
    (C.sobolevJetOperator P k).graph=(C.sobolevGraphEmbedding P k).toLinearMap.range := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨x,y⟩ ⟨f,hf⟩ hx
  have hzero : C.sobolevToL2 P k f=0 := (congrArg Prod.fst hf).trans hx
  have hfzero := C.sobolevToL2_injective P k (hzero.trans (C.sobolevToL2 P k).map_zero.symm)
  have hy := congrArg Prod.snd hf
  simpa only [hfzero,map_zero,Prod.snd_zero] using hy.symm

theorem sobolevJetOperator_closed (k : ℕ) : (C.sobolevJetOperator P k).IsClosed := by
  change IsClosed ((C.sobolevJetOperator P k).graph : Set (C.SobolevSpace P 0 × C.SobolevJetSpace P k))
  rw [C.sobolevJetOperator_graph P k]
  exact (C.sobolevGraphEmbedding P k).isometry.isClosedEmbedding.isClosed_range

theorem sobolevJetOperator_domain (k : ℕ) :
    ((C.sobolevJetOperator P k).domain : Set (C.SobolevSpace P 0))=range (C.sobolevToL2 P k) := by
  ext x
  change x ∈ (C.sobolevJetOperator P k).domain ↔ x ∈ range (C.sobolevToL2 P k)
  rw [LinearPMap.mem_domain_iff,C.sobolevJetOperator_graph P k]
  constructor
  · rintro ⟨y,f,hf⟩
    exact ⟨f,congrArg Prod.fst hf⟩
  · rintro ⟨f,rfl⟩
    exact ⟨C.sobolevCompletedJet P k f,f,rfl⟩

theorem sobolevJetOperator_dense (k : ℕ) :
    Dense ((C.sobolevJetOperator P k).domain : Set (C.SobolevSpace P 0)) := by
  rw [C.sobolevJetOperator_domain P k]
  exact C.sobolevToL2_dense P k

theorem sobolevGraphEmbedding_inclusion (k : ℕ) (f : C.compatible) :
    C.sobolevGraphEmbedding P k (C.sobolevInclusion P k f)=
      (C.sobolevInclusion P 0 f,C.sobolevJetLM P k f) := by
  apply Prod.ext
  · exact C.sobolevToL2_inclusion P k f
  · exact C.sobolevCompletedJet_inclusion P k f

/-- The minimal smooth-graph closure is constructed, with no density-in-graph-norm premise. -/
theorem sobolevJetOperator_graph_closure (k : ℕ) :
    ((C.sobolevJetOperator P k).graph : Set _)=
      closure (range (fun f : C.compatible ↦ (C.sobolevInclusion P 0 f,C.sobolevJetLM P k f))) := by
  rw [C.sobolevJetOperator_graph P k]
  apply Subset.antisymm
  · rintro _ ⟨f,rfl⟩
    refine (C.sobolevInclusion_dense P k).induction ?_
      (isClosed_closure.preimage (C.sobolevGraphEmbedding P k).continuous) f
    rintro _ ⟨s,rfl⟩
    change C.sobolevGraphEmbedding P k (C.sobolevInclusion P k s) ∈ _
    rw [C.sobolevGraphEmbedding_inclusion P k]
    exact subset_closure (mem_range_self _)
  · apply closure_minimal
    · rintro _ ⟨s,rfl⟩
      exact ⟨C.sobolevInclusion P k s,C.sobolevGraphEmbedding_inclusion P k s⟩
    · exact (C.sobolevGraphEmbedding P k).isometry.isClosedEmbedding.isClosed_range

theorem sobolevJetCoordinate_weak_graph (k : ℕ) (z : C.SobolevJetIndex P k)
    (f : C.SobolevSpace P k) :
    (C.sobolevJetCoordinate P k (C.sobolevZeroIndex P k z.1 z.2.1) f,
      C.sobolevJetCoordinate P k z f) ∈
      (WeakJets.weakDerivative volume ((canonicalWord z.2.2.2).map (Pi.basisFun ℝ (Fin n)))).graph := by
  rw [WeakJets.weakDerivative_graph,WeakJets.mem_weakGraph]
  exact (C.sobolevJetCoordinate_weak P k z f).symm

end ANNS.SmoothBundle.CoordinateCover
