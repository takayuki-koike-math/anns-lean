module

public import ANNS.ChapterIII.FaceCW

/-! # Identifying the nodes of the CW complex with the original vertices -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace CWBridge

variable {n : ℕ}

def label (v : SFace K 0) := Classical.choose (Finset.card_eq_one.mp v.property.2)

theorem singleton (v : SFace K 0) : v.val = {label v} :=
  Classical.choose_spec (Finset.card_eq_one.mp v.property.2)

theorem label_injective : Injective (label (K := K)) := by
  intro v w h
  exact Subtype.ext ((singleton v).trans (by rw [h,← singleton w]))

def asNode (s : SFace K n) : s.val ↪ SFace K 0 where
  toFun i := ⟨{i.val},(K.isRelLowerSet_faces s.property.1).2
    (Finset.singleton_subset_iff.mpr i.property) (Finset.singleton_nonempty _),
    Finset.card_singleton _⟩
  inj' := by
    intro i j h
    have he : ({i.val} : Finset ι) = {j.val} := congrArg Subtype.val h
    exact Subtype.ext (Finset.singleton_injective he)

theorem label_node (s : SFace K n) (i : s.val) : label (asNode s i) = i.val :=
  Finset.singleton_injective (singleton (asNode s i)).symm

def nodes (s : SFace K n) := s.val.attach.map (asNode s)

theorem nodes_mem (s : SFace K n) (v : SFace K 0) : v ∈ nodes s ↔ label v ∈ s.val := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    rw [label_node]
    exact i.property
  · intro h
    exact Finset.mem_map.mpr ⟨⟨_,h⟩,Finset.mem_attach _ _,label_injective (label_node _ _)⟩

theorem size (s : SFace K n) : (nodes s).card = s.val.card := by
  simp only [nodes,Finset.card_map,Finset.card_attach]

def nodeEquiv (s : SFace K n) : s.val ≃ nodes s where
  toFun i := ⟨asNode s i,Finset.mem_map.mpr ⟨i,Finset.mem_attach _ _,rfl⟩⟩
  invFun v := ⟨label v.val,(nodes_mem _ _).mp v.property⟩
  left_inv _ := Subtype.ext (label_node _ _)
  right_inv _ := Subtype.ext (label_injective (label_node _ _))

theorem nodes_iff (T : Triangulation X ι) (s : SFace T.complex n) (v : SFace T.complex 0) :
    v ∈ nodes s ↔ patch T v.val ⊆ patch T s.val := by
  rw [nodes_mem,← Finset.singleton_subset_iff,← singleton]
  refine ⟨fun hv _ hx => closedFace_mono hv hx,?_⟩
  intro h
  have hn := (T.complex.isRelLowerSet_faces v.property.1).1
  let z : closedFace v.val := ⟨_,barycenter_mem _ hn⟩
  let x := (coords T v.property.1).symm z
  have he : (T.homeomorph x.val).val = barycenter v.val :=
    congrArg Subtype.val ((coords T v.property.1).apply_symm_apply z)
  have hx : (T.homeomorph x.val).val ∈ closedFace s.val := h x.property
  rw [he] at hx
  exact Carried.mono ⟨barycenter_mem _ hn,fun _ hi => barycenter_pos hn hi⟩ hx

theorem facet (s : SFace K n) (v : SFace K 0) (hv : v ∈ nodes s)
    (hc : 1 < (nodes s).card) : ∃ j : Faces K, nodes j.2 = (nodes s).erase v := by
  let t := s.val.erase (label v)
  have ht : t.Nonempty := by
    rw [size] at hc
    unfold t
    rw [← Finset.card_pos,Finset.card_erase_of_mem ((nodes_mem _ _).mp hv)]
    omega
  have ht' : t ∈ K.faces := (K.isRelLowerSet_faces s.property.1).2 (Finset.erase_subset _ _) ht
  refine ⟨index t ht',?_⟩
  ext w
  rw [nodes_mem,Finset.mem_erase,nodes_mem]
  change label w ∈ s.val.erase (label v) ↔ _
  rw [Finset.mem_erase,ne_eq,label_injective.eq_iff]

theorem common (T : Triangulation X ι) (i j : Faces T.complex)
    (h : (patch T i.2.val ∩ patch T j.2.val).Nonempty) :
    ∃ k : Faces T.complex, patch T k.2.val = patch T i.2.val ∩ patch T j.2.val := by
  let s := i.2.val ∩ j.2.val
  have hn : s.Nonempty := by
    obtain ⟨x,hx,hy⟩ := h
    obtain ⟨t,ht,hc⟩ := carrier_exists hx
    exact hc.nonempty.mono (Finset.subset_inter ht (hc.mono hy))
  have hs : s ∈ T.complex.faces :=
    (T.complex.isRelLowerSet_faces i.2.property.1).2 Finset.inter_subset_left hn
  refine ⟨index s hs,Subset.antisymm ?_ ?_⟩
  · intro x hx
    exact ⟨closedFace_mono Finset.inter_subset_left hx,closedFace_mono Finset.inter_subset_right hx⟩
  · rintro x ⟨hx,hy⟩
    obtain ⟨t,ht,hc⟩ := carrier_exists hx
    exact closedFace_mono (Finset.subset_inter ht (hc.mono hy)) hc.1

end CWBridge
end ANNS.ChapterIII.Triangulations
