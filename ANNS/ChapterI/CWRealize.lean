module

public import ANNS.ChapterI.CWUnique
public import ANNS.ChapterI.CWFaces

/-! # Local finiteness and the canonical global coordinate map
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter Topology.RelCWComplex
open scoped Classical
universe u v w

namespace ANNS.SimplicialStars.Cells.Structure

variable {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
variable (T : Structure X)

def realize (x : X) : realization T.complex :=
  ⟨T.coordinates x,by
    obtain ⟨i,h⟩ := exists_disk x
    exact ⟨T.nodes i,⟨i,rfl⟩,T.on_face h⟩⟩

theorem realize_bijective : Bijective T.realize := by
  refine ⟨fun _ _ h ↦ T.coordinates_injective (congrArg Subtype.val h),?_⟩
  rintro ⟨a,_,⟨i,rfl⟩,ha⟩
  obtain ⟨x,_,hx⟩ := T.realize_face i ha
  exact ⟨x,Subtype.ext hx⟩

def piece (i : Index X) : Set (realization T.complex) :=
  {a | a.val ∈ closedFace (T.nodes i)}

theorem realize_image (i : Index X) : T.realize '' disk i = T.piece i := by
  ext a
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact T.on_face hx
  · intro h
    obtain ⟨x,hx,he⟩ := T.realize_face i (a := a.val) h
    exact ⟨x,hx,Subtype.ext he⟩

variable [T2Space X]

theorem piece_finite : LocallyFinite T.piece := by
  intro x
  obtain ⟨s,_,hx⟩ := x.property
  obtain ⟨v,_,hv⟩ := positive hx
  obtain ⟨p,hp⟩ := closedCell_nonempty 0 v
  let U : Set (realization T.complex) := {y | 0 < y.val v}
  have hu : IsOpen U :=
    isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtypeVal)
  refine ⟨U,hu.mem_nhds hv,((disk_finite T).point_finite p).subset ?_⟩
  rintro i ⟨y,hy,hy'⟩
  have ha : y.val ∈ closedFace (T.nodes i) := hy
  have h : v ∈ T.nodes i := by
    by_contra h
    exact (ne_of_gt (show 0 < y.val v from hy')) (ha.2.1 v h)
  exact (T.nodes_iff i v).mp h hp

theorem finite_closedFaceIn : LocallyFinite (closedFaceIn T.complex) := by
  choose f hf using fun s : T.complex.faces ↦
    (show ∃ i : Index X, T.nodes i = s.val from s.property)
  have hi : Injective f := by
    intro s t e
    exact Subtype.ext ((hf s).symm.trans ((congrArg T.nodes e).trans (hf t)))
  apply (T.piece_finite.comp_injective hi).subset
  intro s x hx
  change x.val ∈ closedFace (T.nodes (f s))
  rw [hf]
  exact hx

end ANNS.SimplicialStars.Cells.Structure
