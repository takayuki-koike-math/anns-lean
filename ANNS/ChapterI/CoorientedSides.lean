module

public import ANNS.ChapterI.ConnectedSides
public import ANNS.ChapterI.GluingAmbientGerms

/-! # I.8.56. A two-sided neighborhood from cooriented local data -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.Hypersurface

variable {X : Type*} [TopologicalSpace X] {Y : Set X}

def side (Y : Set X) (f : X → Bool) (b : Bool) := {x | x ∉ Y ∧ f x=b}

/-- Local coorientation. The sides need only agree as germs at points of Y.
A separating neighborhood, a global defining function and a product tube are not required. -/
structure Coorientation (Y : Set X) where
  label : Y → X → Bool
  compatible : ∀ i : Y, ∀ᶠ j in 𝓝 i, label i =ᶠ[𝓝 j.val] label j
  local_sides : ∀ (i : Y) (s : Set X), s ∈ 𝓝 i.val →
    ∃ W : Set X, IsOpen W ∧ i.val ∈ W ∧ W ⊆ s ∧
      ∀ b, IsOpen (W ∩ side Y (label i) b) ∧ IsConnected (W ∩ side Y (label i) b) ∧
        i.val ∈ closure (W ∩ side Y (label i) b)

variable [RegularSpace X] [ParacompactSpace X]

theorem Coorientation.neighborhood (C : Coorientation Y) (hy : IsClosed Y) (hc : IsConnected Y) :
    ∃ V : Set X, IsOpen V ∧ Y ⊆ V ∧ IsConnected V ∧ Nat.card (ConnectedComponents ↥(Yᶜ ∩ V))=2 := by
  obtain ⟨g,hg⟩ := glueGerms hy C.label C.compatible
  have aux (i : Y) : ∃ W : Set X, IsOpen W ∧ i.val ∈ W ∧
      ∀ b, IsOpen (W ∩ side Y g b) ∧ IsConnected (W ∩ side Y g b) ∧
        i.val ∈ closure (W ∩ side Y g b) := by
    obtain ⟨W,wo,wm,ws,hs⟩ := C.local_sides i {x | g x=C.label i x} (hg i)
    refine ⟨W,wo,wm,fun b ↦ ?_⟩
    have he : W ∩ side Y g b=W ∩ side Y (C.label i) b := by
      ext z
      by_cases hz : z ∈ W
      · have eq : g z=C.label i z := ws hz
        simp only [side,mem_inter_iff,mem_ofPred_eq,eq]
      · simp [hz]
    rw [he]
    exact hs b
  choose W wo wm hw using aux
  let V := ⋃ i,W i
  let S (b : Bool) := V ∩ side Y g b
  have yv : Y ⊆ V := fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,wm ⟨x,hx⟩⟩
  have so (b : Bool) : IsOpen (S b) := by
    dsimp [S,V]
    rw [iUnion_inter]
    exact isOpen_iUnion fun i ↦ (hw i b).1
  have hS (b : Bool) : IsConnected (S b) ∧ Y ⊆ closure (S b) :=
    connected_side hc W wo wm (side Y g b) (fun i ↦ (hw i b).2.1) (fun i ↦ (hw i b).2.2)
  have hc' (b : Bool) : IsPreconnected (S b ∪ Y) :=
    (hS b).1.isPreconnected.subset_closure subset_union_left (union_subset subset_closure (hS b).2)
  have hd : Disjoint (S false) (S true) :=
    Set.disjoint_left.mpr fun x hx hx' ↦ Bool.false_ne_true (hx.2.2.symm.trans hx'.2.2)
  have he : Yᶜ ∩ V=S false ∪ S true := by
    ext x
    cases h : g x <;> simp [S,side,h,and_comm]
  refine ⟨V,isOpen_iUnion wo,yv,⟨hc.nonempty.mono yv,?_⟩,
    two_of_split (hS false).1 (hS true).1 (so false) (so true) hd he⟩
  have hv : V=S false ∪ Y ∪ (S true ∪ Y) := by
    rw [union_union_union_comm,union_self,← he]
    exact Set.Subset.antisymm (fun x hx ↦ or_iff_not_imp_right.mpr fun h ↦ ⟨h,hx⟩)
      (union_subset inter_subset_right yv)
  obtain ⟨y,hy'⟩ := hc.nonempty
  rw [hv]
  exact (hc' false).union' ⟨y,Or.inr hy',Or.inr hy'⟩ (hc' true)

end ANNS.Hypersurface
