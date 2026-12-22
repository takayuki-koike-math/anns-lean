module

public import ANNS.ChapterIII.StellarEdges

/-! # Separating one pair of old vertices

Any point sharing a closed simplex with the new midpoint previously shared
a closed simplex with each endpoint. We only need the first endpoint.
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

namespace Separate
open CWBridge

variable (T : Triangulation X ι) {x y z : X} {S : Set X}


theorem cut (hx : x ∈ vertices T) (hy : y ∈ vertices T) (hne : x ≠ y) :
    ∃ κ : Type, ∃ U : Triangulation X κ, vertices T ⊆ vertices U ∧
    (∀ w z, Adj U w z → Adj T w z) ∧ ¬ Adj U x y ∧
    (∀ z ∈ vertices U, z ∉ vertices T → ∀ w, Adj U w z → Adj T w x) := by
  by_cases h : Adj T x y
  swap
  · exact ⟨ι,T,Subset.rfl,fun _ _ a => a,h,fun _ hz hn => (hn hz).elim⟩
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have hij : i ≠ j := by
    intro e
    subst j
    exact hne (unique T hi hj)
  let s : Finset ι := {i,j}
  have hn : s.Nonempty := ⟨i,Finset.mem_insert_self _ _⟩
  have hs : s ∈ T.complex.faces := by
    obtain ⟨t,ht,hxt,hyt⟩ := h
    exact (T.complex.isRelLowerSet_faces ht).2
      (Finset.insert_subset (label_mem T hi hxt)
        (Finset.singleton_subset_iff.mpr (label_mem T hj hyt))) hn
  let p := T.homeomorph.symm ⟨barycenter s,s,hs,barycenter_mem s hn⟩
  have hp : Carried (T.homeomorph p).val s := by
    simp only [p,Homeomorph.apply_symm_apply]
    exact ⟨barycenter_mem _ hn,fun _ hk => barycenter_pos hn hk⟩
  have distinct (k : ι) (w : X) (hw : (T.homeomorph w).val ∈ closedFace {k}) :
      (T.homeomorph p).val ≠ (T.homeomorph w).val := by
    intro e
    have he : s = {k} := hp.unique (e.symm ▸ Carried.single hw)
    have e' : s.card = 1 := by rw [he,Finset.card_singleton]
    simp [s,hij] at e'
  let U := insertAt T hp
  refine ⟨_,U,fun _ => keep T hp,fun _ _ => refine_adj T hp,?_,?_⟩
  · rintro ⟨u,hu,hux,huy⟩
    obtain ⟨k,hk,hku⟩ := hu.2.1
    have hu' : some i ∈ u := label_mem U (Stellar.lift_old hp hi (distinct i _ hi)) hux
    have hu'' : some j ∈ u := label_mem U (Stellar.lift_old hp hj (distinct j _ hj)) huy
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hku hu'
    · rw [Finset.mem_singleton.mp hk] at hku
      exact hku hu''
  · intro z hz hb w hw
    have e := (new_vertex T hp hz).resolve_left hb
    subst z
    obtain ⟨u,hu,hwu,hpu⟩ := refine_adj T hp hw
    have hsub := hp.mono hpu
    exact ⟨u,hu,hwu,closedFace_mono
      (Finset.singleton_subset_iff.mpr (hsub (Finset.mem_insert_self _ _))) hi⟩

end Separate
end ANNS.ChapterIII.Triangulations
