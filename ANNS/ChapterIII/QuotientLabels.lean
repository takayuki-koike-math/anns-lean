module

public import ANNS.ChapterIII.SeparateStars

/-! # Relabeling closed faces by their images after a finite identification

Each panel embeds in the quotient on the level of vertex labels. The same
label can first occur on two different vertices only on disjoint panels.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace QuotientPanels

open Separate CWBridge FaceDisk

variable {Y : Type} {S : Set X} {f : X → Y} {T : Triangulation X ι}


structure Marking (T : Triangulation X ι) (f : X → Y) (S : Set X) : Prop where
  marked : S ⊆ vertices T
  separated : ∀ z ∈ vertices T, ¬ Shared T S z
  collision : ∀ x y, f x = f y → x ≠ y → x ∈ S

def pt (T : Triangulation X ι) (s : T.complex.faces) (i : s.val) : X :=
  T.homeomorph.symm ⟨_,s.val,s.property,closedFace_mono
    (Finset.singleton_subset_iff.mpr i.property)
    (barycenter_mem {i.val} (Finset.singleton_nonempty _))⟩

theorem pt_label (s : T.complex.faces) (i : s.val) :
    (T.homeomorph (pt T s i)).val ∈ closedFace {i.val} := by
  simp only [pt,Homeomorph.apply_symm_apply]
  exact barycenter_mem _ (Finset.singleton_nonempty _)

theorem pt_patch (s : T.complex.faces) (i : s.val) : pt T s i ∈ patch T s.val :=
  closedFace_mono (Finset.singleton_subset_iff.mpr i.property) (pt_label s i)

theorem pt_eq {s t : T.complex.faces} {i : s.val} {j : t.val} :
    pt T s i = pt T t j ↔ i.val = j.val := by
  constructor
  · intro h
    have hi := pt_label s i
    rw [h] at hi
    exact Finset.singleton_injective ((Carried.single hi).unique (Carried.single (pt_label t j)))
  · intro h
    have hi := pt_label s i
    rw [h] at hi
    exact unique T hi (pt_label t j)

theorem marked_in_patch {x : X} (h : Marking T f S) (hx : x ∈ S)
    {s : T.complex.faces} (hs : x ∈ patch T s.val) : ∃ i : s.val, x = pt T s i := by
  obtain ⟨i,hi⟩ := h.marked hx
  exact ⟨⟨i,label_mem T hi hs⟩,unique T hi (pt_label _ _)⟩

theorem marked_unique (h : Marking T f S) {s : T.complex.faces} {i j : s.val}
    (hi : pt T s i ∈ S) (hj : pt T s j ∈ S) : i = j := by
  by_contra hne
  exact h.separated _ (h.marked hi) ⟨_,hi,_,hj,fun e => hne (Subtype.ext (pt_eq.mp e)),
    ⟨_,s.property,pt_patch s i,pt_patch s i⟩,⟨_,s.property,pt_patch s j,pt_patch s i⟩⟩

theorem collision_disjoint (h : Marking T f S) {s t : T.complex.faces} {i : s.val} {j : t.val}
    (he : f (pt T s i) = f (pt T t j)) (hne : i.val ≠ j.val) (k : s.val) (l : t.val)
    (hk : f (pt T s k) = f (pt T t l)) : k = i := by
  have hd := mt pt_eq.mp hne
  have hi := h.collision _ _ he hd
  have hj := h.collision _ _ he.symm (Ne.symm hd)
  by_cases e : pt T s k = pt T t l
  · have hkt := pt_patch t l
    rw [← e] at hkt
    exact (h.separated _ ⟨k.val,pt_label s k⟩ ⟨_,hi,_,hj,hd,
      ⟨_,s.property,pt_patch s i,pt_patch s k⟩,⟨_,t.property,pt_patch t j,hkt⟩⟩).elim
  exact marked_unique h (h.collision _ _ hk e) hi

variable (h : Marking T f S)

def label (h : Marking T f S) (s : T.complex.faces) : s.val ↪ Y where
  toFun i := f (pt T s i)
  inj' := by
    intro i j e
    by_cases he : pt T s i = pt T s j
    · exact Subtype.ext (pt_eq.mp he)
    exact marked_unique h (h.collision _ _ e he) (h.collision _ _ e.symm (Ne.symm he))

def imageFace (h : Marking T f S) (s : T.complex.faces) : Finset Y :=
  Finset.univ.map (label h s)

def equiv (h : Marking T f S) (s : T.complex.faces) : s.val ≃ imageFace h s :=
  Equiv.ofBijective (fun i => ⟨label h s i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩) (by
    constructor
    · exact fun _ _ e => (label h s).injective (congrArg Subtype.val e)
    · intro j
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp j.property
      exact ⟨i,Subtype.ext hi⟩)

def panel (h : Marking T f S) (s : T.complex.faces) :
    patch T s.val ≃ₜ closedFace (imageFace h s) :=
  (coords T s.property).trans (relabel (equiv h s))

theorem panel_val (s : T.complex.faces) (x : patch T s.val) (i : s.val) :
    (panel h s x).val (f (pt T s i)) = (T.homeomorph x.val).val i.val := by
  change transfer (equiv h s) (T.homeomorph x.val).val ((equiv h s) i).val = _
  simp [transfer]

end QuotientPanels
end ANNS.ChapterIII.Triangulations
