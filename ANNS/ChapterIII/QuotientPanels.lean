module

public import ANNS.ChapterIII.QuotientLabels

/-! # Panel coordinates distinguish exactly the fibers

In the absence of a label collision the original barycentric coordinates
are recovered. When labels from two distinct vertices coincide, the
panels have just this one label in common.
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


theorem support_single {s : Finset ι} {x : ι → ℝ} {j : ι}
    (hx : x ∈ closedFace s) (h : ∀ i, x i ≠ 0 → i = j) : x ∈ closedFace {j} := by
  obtain ⟨t,_,ht⟩ := carrier_exists hx
  exact closedFace_mono (fun i hi => Finset.mem_singleton.mpr (h i (ht.2 i hi).ne')) ht.1

variable (h : Marking T f S) {s t : T.complex.faces}
    {a : patch T s.val} {b : patch T t.val}

theorem nonzero {v : Y} (hv : (panel h s a).val v ≠ 0) :
    ∃ i : s.val, f (pt T s i) = v ∧
      (T.homeomorph a.val).val i.val = (panel h s a).val v := by
  have hm : v ∈ imageFace h s := by
    by_contra hn
    exact hv ((panel h s a).property.2.1 _ hn)
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hm
  change f (pt T s i) = _ at hi
  exact ⟨i,hi,by rw [← hi,panel_val]⟩

theorem vertex_image {i : s.val} (e : a.val = pt T s i) :
    (panel h s a).val ∈ closedFace {f a.val} := by
  refine support_single (panel h s a).property ?_
  intro v hv
  obtain ⟨j,hj,he⟩ := nonzero h hv
  have hne : (T.homeomorph a.val).val j.val ≠ 0 := he.symm ▸ hv
  have hji : j = i := by
    apply Subtype.ext
    by_contra hji
    rw [e] at hne
    exact hne ((pt_label s i).2.1 _ (mt Finset.mem_singleton.mp hji))
  rw [← hj,hji,e]

theorem push_step (e : a.val = b.val) (v : Y) (hv : (panel h s a).val v ≠ 0) :
    (panel h s a).val v = (panel h t b).val v := by
  obtain ⟨i,hi,he⟩ := nonzero h hv
  have hm : i.val ∈ t.val := by
    by_contra hn
    exact hv (he.symm.trans (by rw [e]; exact b.property.2.1 _ hn))
  let j : t.val := ⟨_,hm⟩
  have hj : v = f (pt T t j) := hi.symm.trans (congrArg f (pt_eq.mpr rfl))
  apply he.symm.trans
  rw [e,hj,panel_val]

theorem push (e : f a.val = f b.val) : (panel h s a).val = (panel h t b).val := by
  by_cases he : a.val = b.val
  · funext v
    by_cases hv : (panel h s a).val v = 0
    · by_cases hw : (panel h t b).val v = 0
      · exact hv.trans hw.symm
      · exact (push_step h he.symm v hw).symm
    exact push_step h he v hv
  obtain ⟨i,hi⟩ := marked_in_patch h (h.collision _ _ e he) (s := s) a.property
  obtain ⟨j,hj⟩ := marked_in_patch h (h.collision _ _ e.symm (Ne.symm he)) (s := t) b.property
  apply single_unique (vertex_image h (a := a) hi)
  rw [e]
  exact vertex_image h hj

theorem pull_step (e : (panel h s a).val = (panel h t b).val)
    (he : ∀ i : s.val, ∀ j : t.val, f (pt T s i) = f (pt T t j) → i.val = j.val)
    (k : ι) (hk : (T.homeomorph a.val).val k ≠ 0) :
    (T.homeomorph a.val).val k = (T.homeomorph b.val).val k := by
  have hm : k ∈ s.val := by
    by_contra hn
    exact hk (a.property.2.1 _ hn)
  let i : s.val := ⟨k,hm⟩
  have hv : (panel h t b).val (f (pt T s i)) ≠ 0 := by
    rw [← e,panel_val]
    exact hk
  obtain ⟨j,hj,hc⟩ := nonzero h hv
  rw [← e,panel_val,← he i j hj.symm] at hc
  exact hc.symm

theorem pull_collision (e : (panel h s a).val = (panel h t b).val)
    {i : s.val} {j : t.val} (he : f (pt T s i) = f (pt T t j)) (hne : i.val ≠ j.val) :
    a.val = pt T s i := by
  refine unique T (support_single a.property ?_) (pt_label s i)
  intro k hk
  have hm : k ∈ s.val := by
    by_contra hn
    exact hk (a.property.2.1 _ hn)
  let u : s.val := ⟨k,hm⟩
  have hv : (panel h t b).val (f (pt T s u)) ≠ 0 := by
    rw [← e,panel_val]
    exact hk
  obtain ⟨l,hl,_⟩ := nonzero h hv
  exact congrArg Subtype.val (collision_disjoint h he hne u l hl.symm)

theorem pull (e : (panel h s a).val = (panel h t b).val) : f a.val = f b.val := by
  by_cases he : ∀ i : s.val, ∀ j : t.val, f (pt T s i) = f (pt T t j) → i.val = j.val
  · apply congrArg f
    apply T.homeomorph.injective
    apply Subtype.ext
    funext k
    by_cases ha : (T.homeomorph a.val).val k = 0
    · by_cases hb : (T.homeomorph b.val).val k = 0
      · exact ha.trans hb.symm
      · exact (pull_step h e.symm (fun j i h => (he i j h.symm).symm) k hb).symm
    exact pull_step h e he k ha
  push Not at he
  obtain ⟨i,j,he,hne⟩ := he
  rw [pull_collision h e he hne,pull_collision h e.symm he.symm hne.symm,he]

end QuotientPanels
end ANNS.ChapterIII.Triangulations
