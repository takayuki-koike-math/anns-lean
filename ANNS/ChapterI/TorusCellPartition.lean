module

public import ANNS.ChapterI.TorusCells

/-! # I.8.11. Open cells and the square attaching map -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.TorusHeight

open CircleHeight

def edgePoint (t : Interior) : circle := ⟨(openCell t).val,(openCell t).property.1⟩

theorem edge_embedding : IsEmbedding edgePoint := by
  let f : CircleHeight.punctured → circle := fun z ↦ ⟨z.val,z.property.1⟩
  have he : IsEmbedding f :=
    IsEmbedding.of_comp (continuous_subtypeVal.subtype_mk _) continuous_subtypeVal
      IsEmbedding.subtypeVal
  exact he.comp openCell.isEmbedding

theorem edge_ne (t : Interior) : edgePoint t ≠ vertex :=
  fun h ↦ (openCell t).property.2 (congrArg Subtype.val h)

theorem edge_cover (x : circle) : x = vertex ∨ ∃ t,edgePoint t = x := by
  by_cases h : x.val = south
  · exact Or.inl (Subtype.ext h)
  · obtain ⟨t,ht⟩ := openCell.surjective ⟨x.val,x.property,h⟩
    exact Or.inr ⟨t,Subtype.ext (congrArg (fun y : CircleHeight.punctured ↦ y.val) ht)⟩

def firstEdge (t : Interior) := cells (vertex,edgePoint t)
def secondEdge (t : Interior) := cells (edgePoint t,vertex)
def face (q : Interior × Interior) := cells (edgePoint q.1,edgePoint q.2)

theorem open_embeddings : IsEmbedding firstEdge ∧ IsEmbedding secondEdge ∧ IsEmbedding face := by
  refine ⟨cells.isEmbedding.comp ?_,cells.isEmbedding.comp ?_,
    cells.isEmbedding.comp (edge_embedding.prodMap edge_embedding)⟩
  · exact IsEmbedding.of_comp (continuous_const.prodMk edge_embedding.continuous)
      continuous_snd edge_embedding
  · exact IsEmbedding.of_comp (edge_embedding.continuous.prodMk continuous_const)
      continuous_fst edge_embedding

theorem partition (x : torus) : x = cells (vertex,vertex) ∨
    x ∈ range firstEdge ∨ x ∈ range secondEdge ∨ x ∈ range face := by
  obtain ⟨⟨a,b⟩,rfl⟩ := cells.surjective x
  rcases edge_cover a with rfl|⟨s,rfl⟩ <;> rcases edge_cover b with rfl|⟨t,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨t,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨(s,t),rfl⟩))

theorem disjoint_cells :
    cells (vertex,vertex) ∉ range firstEdge ∪ range secondEdge ∪ range face ∧
    Disjoint (range firstEdge) (range secondEdge) ∧
    Disjoint (range face) (range firstEdge ∪ range secondEdge) := by
  refine ⟨?_,Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_⟩
  · rintro ((⟨s,h⟩|⟨s,h⟩)|⟨q,h⟩)
    · exact edge_ne s (congrArg Prod.snd (cells.injective h))
    · exact edge_ne s (congrArg Prod.fst (cells.injective h))
    · exact edge_ne q.1 (congrArg Prod.fst (cells.injective h))
  · rintro _ ⟨s,rfl⟩ ⟨t,h⟩
    exact edge_ne t (congrArg Prod.fst (cells.injective h))
  · rintro _ ⟨q,rfl⟩ (⟨t,h⟩|⟨t,h⟩)
    · exact edge_ne q.1 (congrArg Prod.fst (cells.injective h.symm))
    · exact edge_ne q.2 (congrArg Prod.snd (cells.injective h.symm))

end ANNS.TorusHeight
