module

public import Oka.SteinClosed
public import Oka.SteinManifolds

/-! Closed affine realizations are equivalent to the Stein conditions with bounded local embedding dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}


section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {f : X → V}

theorem Presentation.closed_stein (h : Presentation A f) (hf : Topology.IsClosedEmbedding f) :
    IsStein A := by
  let e := (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
  obtain ⟨s,hs⟩ := h.coordinate_map e
  have he : Topology.IsClosedEmbedding (A.tuple s) := by
    rw [hs]; exact e.toHomeomorph.isClosedEmbedding.comp hf
  apply h.stein
  intro K hk
  obtain ⟨r,hr⟩ := (hk.image he.continuous).isBounded.subset_closedBall 0
  apply (he.isCompact_preimage (isCompact_closedBall 0 (max 0 r))).of_isClosed_subset
    (A.hull_closed _)
  intro x hx
  rw [mem_preimage,Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (le_max_left 0 r)).mpr
  intro i
  apply hx (s i) (max 0 r)
  intro y hy
  have hb := Metric.mem_closedBall.mp (hr (mem_image_of_mem _ hy))
  rw [dist_zero_right] at hb
  exact (norm_le_pi_norm (A.tuple s y) i).trans (hb.trans (le_max_right _ _))

theorem Presentation.dimension (h : Presentation A f) :
    EmbeddingDimensionLE A (Module.finrank ℂ V) := by
  let e := (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
  obtain ⟨s,hs⟩ := h.coordinate_map e
  intro p
  refine ⟨⊤,trivial,s,?_⟩
  intro U hu a
  obtain ⟨g,hg,he⟩ := h.localRep p U hu a
  refine ⟨g ∘ e.symm,?_,?_⟩
  · change AnalyticAt ℂ (g ∘ e.symm) (A.tuple s p)
    rw [hs]
    exact hg.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _)
  · filter_upwards [he] with y hy _ hU
    change _ = (g ∘ e.symm) (A.tuple s y)
    rw [hs]
    simpa only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using hy hU

theorem affine_subspace_stein {S : Set V} (hs : IsClosed S)
    (ha : ∀ x ∈ S, Second.AnalyticSetAt S x) : IsStein (subspace S) :=
  (subspace_presentation ha).closed_stein hs.isClosedEmbedding_subtypeVal

theorem affine_subspace_cartan {S : Set V} (hs : IsClosed S)
    (ha : ∀ x ∈ S, Second.AnalyticSetAt S x)
    {M : SheafOfModules.{0} (Intrinsic.structureOn V S)} (hm : Coherent (Intrinsic.structureOn V S) M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) ∧
      ∀ q : ℕ, 0 < q → Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) := by
  let := FiniteDimensional.proper ℂ V
  let := hs.isLocallyClosed.locallyCompactSpace
  have H := affine_subspace_stein hs ha
  exact ⟨H.transportA (R := Intrinsic.structureOn V S) (N := M) rfl hm,
    fun _ hq => H.transportB (R := Intrinsic.structureOn V S) (N := M) rfl hm hq⟩
end

theorem closed_embedding_iff [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X] :
    (∃ n : ℕ, ∃ f : X → (Fin n → ℂ), Topology.IsClosedEmbedding f ∧ Presentation A f) ↔
      IsStein A ∧ ∃ d, EmbeddingDimensionLE A d := by
  constructor
  · rintro ⟨n,f,hf,h⟩
    exact ⟨h.closed_stein hf,_,h.dimension⟩
  · rintro ⟨H,d,D⟩
    obtain ⟨t,he,hc,ha,_⟩ := H.closed_embedding D
    exact ⟨_,A.tuple t,he,he.toIsEmbedding,fun p => ha (A.tuple t p),
      H.calculus t,fun p => hc.repr p trivial⟩

end Oka.Stein
