module

public import ANNS.ChapterI.TorusHandleArcs

/-! # I.8.11. Attaching maps, seams and quotient topology -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.TorusHeight.Attach

open Real CircleHeight Topology
open scoped ContDiff

/-- An attachment by two actual embedded pieces. The last two fields specify
the entire gluing locus on both pieces. -/
structure Gluing {B H : Type*} [TopologicalSpace B] [TopologicalSpace H]
    (X : Set Space) (b : B → Space) (h : H → Space)
    (boundary : B → Prop) (face : H → Prop) : Prop where
  baseEmbedding : IsEmbedding b
  handleEmbedding : IsEmbedding h
  cover : range b ∪ range h = X
  boundary_mem : ∀ y, b y ∈ range h → boundary y
  attaching : ∀ z, h z ∈ range b ↔ face z

namespace Gluing
variable {B H : Type*} [TopologicalSpace B] [TopologicalSpace H]
    {X : Set Space} {b : B → Space} {h : H → Space}
    {boundary : B → Prop} {face : H → Prop}
    (G : Gluing X b h boundary face)

/-- The attaching map lands in the indicated boundary and is an embedding. -/
def attachMap (x : {z // face z}) : {y // boundary y} :=
  ⟨((G.attaching x.val).mpr x.property).choose,G.boundary_mem _
    ⟨x.val,((G.attaching x.val).mpr x.property).choose_spec.symm⟩⟩

theorem attachMap_spec (x : {z // face z}) :
    b (G.attachMap x).val = h x.val := ((G.attaching x.val).mpr x.property).choose_spec

theorem attachMap_embedding : IsEmbedding G.attachMap := by
  apply ((G.baseEmbedding.comp IsEmbedding.subtypeVal).of_comp_iff).mp
  have he : (b ∘ Subtype.val) ∘ G.attachMap = h ∘ Subtype.val :=
    funext (fun x ↦ G.attachMap_spec x)
  rw [he]
  exact G.handleEmbedding.comp IsEmbedding.subtypeVal

def glue (x : B ⊕ H) : X :=
  ⟨Sum.elim b h x,by
    rw [← G.cover]
    cases x with
    | inl u => exact Or.inl ⟨u,rfl⟩
    | inr v => exact Or.inr ⟨v,rfl⟩⟩

theorem glue_quotient [CompactSpace B] [CompactSpace H] : IsQuotientMap G.glue := by
  apply IsQuotientMap.of_surjective_continuous
  · rintro ⟨x,hx⟩
    rw [← G.cover] at hx
    rcases hx with ⟨u,rfl⟩|⟨v,rfl⟩
    · exact ⟨Sum.inl u,rfl⟩
    · exact ⟨Sum.inr v,rfl⟩
  · exact (G.baseEmbedding.continuous.sumElim G.handleEmbedding.continuous).subtype_mk _

theorem seam (u : B) (v : H) : G.glue (.inl u) = G.glue (.inr v) ↔
    ∃ hv : face v, u = (G.attachMap ⟨v,hv⟩).val := by
  constructor
  · intro hv
    have he : b u = h v := congrArg Subtype.val hv
    have hf := (G.attaching v).mp ⟨u,he⟩
    exact ⟨hf,G.baseEmbedding.injective (he.trans (G.attachMap_spec ⟨v,hf⟩).symm)⟩
  · rintro ⟨hv,rfl⟩
    exact Subtype.ext (G.attachMap_spec ⟨v,hv⟩)

end Gluing

theorem union_image {B H : Type*} (b : B → Pairs) (h : H → Pairs) (c : ℝ)
    (hc : ∀ p : Pairs, p ∈ range b ∨ p ∈ range h ↔ (coords p).1 ≤ c) :
    range (coords ∘ b) ∪ range (coords ∘ h) = closedLevel c := by
  ext x
  by_cases hx : x ∈ torus
  · obtain ⟨p,rfl⟩ := coords_surj x hx
    rw [mem_union,range_comp,range_comp,coords_embedding.injective.mem_set_image,
      coords_embedding.injective.mem_set_image]
    exact (hc p).trans ⟨fun hp ↦ ⟨hx,hp⟩,fun hp ↦ hp.2⟩
  · constructor
    · rintro (⟨y,rfl⟩|⟨y,rfl⟩) <;> exact (hx (chartProduct _).property).elim
    · intro h; exact (hx h.1).elim

end ANNS.TorusHeight.Attach
