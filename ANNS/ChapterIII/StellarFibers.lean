module

public import ANNS.ChapterIII.StellarWeights

/-! # Gluing the local stellar coordinate systems through a proper map

Only marked points may be identified. Two centers with equal image and
different preimages belong to disjoint old faces. Their new labels may
coincide, but their panels have no old label in common.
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

namespace Simultaneous

open CWBridge

variable {Y : Type} {S : Set X} {T : Triangulation X ι}


open Stellar

variable (hs : Small T S) (f : X → Y) {s t : MaxFace T} {x y : X}

def encode (hs : Small T S) (f : X → Y) (s : MaxFace T) (x : X) : ι ⊕ Y → ℝ :=
  shift (f (center hs s).point) (Stellar.lift (center hs s).carried (T.homeomorph x).val)

theorem marked_value (hx : x ∈ tile s) (hm : x ∈ S) :
    encode hs f s x ∈ closedFace {Sum.inr (f x)} := by
  have h := (center hs s).marks _ hm hx
  subst x
  have hl := lift_self (center hs s).carried
  rw [encode,shifted _ _ ⟨_,hl⟩]
  have he : ({none} : Finset (Option ι)).map (slot (f (center hs s).point)) =
      {Sum.inr (f (center hs s).point)} := Finset.map_singleton _ _
  rw [← he]
  exact (FaceDisk.relabel _ _).property

theorem on_overlap (hx : x ∈ tile s) (hy : x ∈ tile t) : encode hs f s x = encode hs f t x := by
  by_cases he : (center hs s).point = (center hs t).point
  · have h (u v : Finset ι) (p q : X) (hp : Carried (T.homeomorph p).val u)
        (hq : Carried (T.homeomorph q).val v) (e : p = q) :
        shift (f p) (Stellar.lift hp (T.homeomorph x).val) =
          shift (f q) (Stellar.lift hq (T.homeomorph x).val) := by
      subst q
      have := hp.unique hq
      subst v
      rfl
    exact h _ _ _ _ _ _ he
  have h₁ := no_mark_overlap hs hx hy he
  have h₂ := no_mark_overlap hs hy hx (Ne.symm he)
  funext v
  cases v <;> simp [encode,shift,Stellar.lift,h₁,h₂]

theorem read_old {i : ι} (hx : x ∈ tile s) (hi : encode hs f s x (.inl i) ≠ 0) :
    i ∈ s.val.val := by
  have h := lift_closed (center hs s).carried hx
  exact Finset.some_mem_insertNone.mp (by_contra fun hn => hi (h.2.1 (some i) hn))

theorem read_new {v : Y} (hv : encode hs f s x (.inr v) ≠ 0) :
    v = f (center hs s).point := by
  by_contra hn
  exact hv (ite_eq_right hn)

theorem new_only (hs' : ∀ i, encode hs f s x (.inl i) = 0)
    (hx : x ∈ tile s) : x = (center hs s).point := by
  let z := Stellar.lift (center hs s).carried (T.homeomorph x).val
  have hz : z ∈ closedFace ({none} : Finset (Option ι)) := by
    obtain ⟨u,_,hu⟩ := carrier_exists (lift_closed (center hs s).carried hx)
    refine closedFace_mono ?_ hu.1
    rintro (_|i) hi
    · exact Finset.mem_singleton_self _
    exact ((hu.2 _ hi).ne' (hs' i)).elim
  have e := single_unique hz (lift_self (center hs s).carried)
  unfold z at e
  apply_fun collapse (T.homeomorph (center hs s).point).val at e
  rw [collapse_lift,collapse_lift] at e
  exact T.homeomorph.injective (Subtype.ext e)

theorem same_fibers (hc : ∀ x y, f x = f y → x ≠ y → x ∈ S)
    (hx : x ∈ tile s) (hy : y ∈ tile t) : f x = f y ↔ encode hs f s x = encode hs f t y := by
  constructor
  · intro e
    by_cases he : x = y
    · subst y
      exact on_overlap hs f hx hy
    apply single_unique (marked_value hs f hx (hc _ _ e he))
    rw [e]
    exact marked_value hs f hy (hc _ _ e.symm (Ne.symm he))
  intro e
  by_cases he : f (center hs s).point = f (center hs t).point
  · by_cases hm : (center hs s).point = (center hs t).point
    · unfold encode at e
      rw [he] at e
      have hu := shift_injective _ e
      apply_fun collapse (T.homeomorph (center hs s).point).val at hu
      rw [collapse_lift,hm,collapse_lift] at hu
      exact congrArg f (T.homeomorph.injective (Subtype.ext hu))
    have ha := hc _ _ he hm
    have hb := hc _ _ he.symm (Ne.symm hm)
    have hz (i : ι) : encode hs f s x (.inl i) = 0 := by
      by_contra hn
      have hs₁ := read_old hs f hx hn
      rw [e] at hn
      have ht₁ := read_old hs f hy hn
      have hi := barycenter_mem {i} (Finset.singleton_nonempty _)
      let p := T.homeomorph.symm ⟨_,s.val.val,s.val.property,
        closedFace_mono (Finset.singleton_subset_iff.mpr hs₁) hi⟩
      refine hm (hs s.val t.val _ ha _ hb (center hs s).mem (center hs t).mem ⟨p,?_⟩)
      simp only [p,patch,mem_inter_iff,mem_ofPred_eq,Homeomorph.apply_symm_apply]
      exact ⟨closedFace_mono (Finset.singleton_subset_iff.mpr hs₁) hi,
        closedFace_mono (Finset.singleton_subset_iff.mpr ht₁) hi⟩
    rw [new_only hs f hz hx,new_only hs f (fun i => by rw [← e]; exact hz i) hy]
    exact he
  have hz : height (center hs s).carried (T.homeomorph x).val = 0 := by
    have hw := congrFun e (.inr (f (center hs s).point))
    simpa [encode,shift,Stellar.lift,he] using hw
  have hw : height (center hs t).carried (T.homeomorph y).val = 0 := by
    have hw := congrFun e.symm (.inr (f (center hs t).point))
    simpa [encode,shift,Stellar.lift,Ne.symm he] using hw
  apply congrArg f
  apply T.homeomorph.injective
  apply Subtype.ext
  funext i
  simpa [encode,shift,Stellar.lift,hz,hw] using congrFun e (.inl i)

end Simultaneous
end ANNS.ChapterIII.Triangulations
