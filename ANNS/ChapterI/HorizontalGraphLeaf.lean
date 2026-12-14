module

public import ANNS.ChapterI.HorizontalPlaque

/-! # I.8.68. A parallel section is exactly a maximal union of connected plaques -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.CousinData.Cocycle

open Bundle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [MulAction G F] (c : Cocycle ι X G)

variable [TopologicalSpace F] [ContinuousSMul G F]

/-- Two points belonging to a common connected horizontal plaque. -/
def inPlaque (z w : c.TotalSpace (F := F)) : Prop :=
  ∃ (i : ι) (v : F) (x y : c.U i), y ∈ connectedComponent x ∧
    c.point i v x=z ∧ c.point i v y=w

/-- Finite chains of intersecting connected plaques, including the zero-length chain. -/
def horizontal (z : c.TotalSpace (F := F)) : Set (c.TotalSpace (F := F)) :=
  {w | Relation.EqvGen c.inPlaque z w}

namespace ParallelValues

variable {c} (w : c.ParallelValues F)

theorem point_in_graph (i : ι) (v : F) (x : c.U i) :
    c.point i v x ∈ range w.graph ↔ w.val i x=v := by
  constructor
  · rintro ⟨y,h⟩
    have hy : y=x.val := congrArg c.projection h
    subst y
    have h' := (w.graph_chart i x.property).symm.trans
      ((congrArg (c.localTrivialization i) h).trans (c.point_triv i v x))
    exact congrArg Prod.snd h'
  · intro h
    exact ⟨x,(w.graph_eq i x.property).trans (by rw [h])⟩

theorem same_graph {z u : c.TotalSpace (F := F)} (h : u ∈ c.horizontal z) :
    z ∈ range w.graph ↔ u ∈ range w.graph := by
  change Relation.EqvGen c.inPlaque z u at h
  induction h with
  | rel z u hu =>
    obtain ⟨i,v,x,y,hy,rfl,rfl⟩ := hu
    have he : w.val i x=w.val i y := (w.locally i).apply_eq_of_isPreconnected
      isPreconnected_connectedComponent mem_connectedComponent hy
    rw [w.point_in_graph,w.point_in_graph,he]
  | refl => exact Iff.rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

theorem nearby [LocallyPathConnectedSpace X] (x : X) :
    ∀ᶠ y in 𝓝 x,c.inPlaque (w.graph x) (w.graph y) := by
  obtain ⟨i,hi⟩ := c.cover x
  let : LocallyPathConnectedSpace (c.U i) := (c.isOpen_U i).locallyPathConnectedSpace
  let a : c.U i := ⟨x,hi⟩
  rw [← map_nhds_subtypeVal_eq_nhds hi ((c.isOpen_U i).mem_nhds hi),Filter.eventually_map]
  filter_upwards [isClopen_connectedComponent.isOpen.mem_nhds (mem_connectedComponent (x := a))]
    with y hy
  have he : w.val i x=w.val i y := (w.locally i).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent mem_connectedComponent hy
  refine ⟨i,w.val i x,a,y,hy,(w.graph_eq i hi).symm,?_⟩
  rw [he]
  exact (w.graph_eq i y.property).symm

theorem graph_leaf [PreconnectedSpace X] [LocallyPathConnectedSpace X] (x : X) :
    c.horizontal (w.graph x)=range w.graph := by
  let L (z : X) := w.graph z ∈ c.horizontal (w.graph x)
  have hl : IsLocallyConstant L := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [w.nearby y] with z hz
    have h := Relation.EqvGen.rel _ _ hz
    exact propext ⟨fun hy ↦ Relation.EqvGen.trans _ _ _ hy (Relation.EqvGen.symm _ _ h),
      fun hy ↦ Relation.EqvGen.trans _ _ _ hy h⟩
  ext z
  constructor
  · exact fun h ↦ (w.same_graph h).mp ⟨x,rfl⟩
  · rintro ⟨y,rfl⟩
    change L y
    rw [hl.apply_eq_of_preconnectedSpace y x]
    exact Relation.EqvGen.refl _

end ParallelValues

end ANNS.CousinData.Cocycle
