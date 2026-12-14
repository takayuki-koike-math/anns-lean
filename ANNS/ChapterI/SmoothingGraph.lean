module

public import ANNS.ChapterI.WhitneyVectorApproximation

/-! # I.8.12. Simultaneous control of chart membership over a locally finite closed cover. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.RelativeSmoothing

variable {ι M N F : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [NormedAddCommGroup F]

theorem countable [SigmaCompactSpace M] {K : ι → Set M} (hf : LocallyFinite K)
    (hn : ∀ i,(K i).Nonempty) : Countable ι := by
  apply countable_univ_iff.mp
  apply (countable_iUnion fun n ↦
    (hf.finite_nonempty_inter_compact (isCompact_compactCovering M n)).countable).mono
  intro i _
  obtain ⟨x,hx⟩ := hn i
  obtain ⟨n,hn⟩ := mem_iUnion.mp ((iUnion_compactCovering M).symm ▸ mem_univ x :
    x ∈ ⋃ n,compactCovering M n)
  exact mem_iUnion.mpr ⟨n,x,hx,hn⟩

def allowed (K : ι → Set M) (U : ι → Set N) : Set (M × N) :=
  {z | ∀ i,z.1 ∈ K i → z.2 ∈ U i}

theorem allowed_open {K : ι → Set M} {U : ι → Set N} (hf : LocallyFinite K)
    (hk : ∀ i,IsClosed (K i)) (hu : ∀ i,IsOpen (U i)) : IsOpen (allowed K U) := by
  have he : allowed K U = (⋃ i,K i ×ˢ (U i)ᶜ)ᶜ := by
    ext z
    simp [allowed]
  rw [he]
  have hL : LocallyFinite (fun i ↦ K i ×ˢ (U i)ᶜ) := (hf.preimage_continuous (continuous_fst (Y:=N))).subset
    (fun i z hz ↦ hz.1)
  exact (hL.isClosed_iUnion (fun i ↦ (hk i).prod (hu i).isClosed_compl)).isOpen_compl

theorem precision {f : M → N} (hf : Continuous f) {G : Set (M × N)}
    (ho : IsOpen G) (hg : ∀ x,(x,f x) ∈ G) (e : OpenPartialHomeomorph N F)
    {K : Set M} (hk : IsCompact K) (he : MapsTo f K e.source) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K,∀ w : F,‖w‖ < ε →
      e (f x)+w ∈ e.target ∧ (x,e.symm (e (f x)+w)) ∈ G := by
  let A : M × F → F := fun z ↦ e (f z.1)+z.2
  let B := {z : M × F | A z ∈ e.target ∧ (z.1,e.symm (A z)) ∈ G}
  have hsub : K ×ˢ ({0} : Set F) ⊆ interior B := by
    rintro ⟨x,w⟩ ⟨hx,rfl : w = 0⟩
    have hf' : ContinuousAt (f ∘ Prod.fst) (x,(0 : F)) := (hf.comp continuous_fst).continuousAt
    have he' : (f ∘ Prod.fst) (x,(0 : F)) ∈ e.source := he hx
    have hc : ContinuousAt A (x,0) :=
      ((e.continuousAt he').comp hf').add
        continuous_snd.continuousAt
    have ht : A (x,0) ∈ e.target := by simpa [A] using e.map_source (he hx)
    have hy : (x,e.symm (A (x,0))) ∈ G := by simpa [A,e.left_inv (he hx)] using hg x
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem (hc.preimage_mem_nhds (e.open_target.mem_nhds ht))
      ((continuous_fst.continuousAt.prodMk_nhds ((e.symm.continuousAt ht).comp hc))
        (ho.mem_nhds hy))
  obtain ⟨u,v,_,hv,hku,hv0,huv⟩ := generalized_tube_lemma hk isCompact_singleton isOpen_interior hsub
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hv0 (mem_singleton _)))
  exact ⟨ε,hε,fun x hx w hw ↦ interior_subset (huv (show (x,w) ∈ u ×ˢ v from ⟨hku hx,hb (by simpa using hw)⟩))⟩

end ANNS.RelativeSmoothing
