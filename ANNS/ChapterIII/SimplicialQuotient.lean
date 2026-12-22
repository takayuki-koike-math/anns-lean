module

public import ANNS.ChapterIII.SimplicialComplement

/-! # Quotients by vertex permutations after two subdivisions

Freeness is unnecessary. The first subdivision distinguishes the
vertices of any simplex by the sizes of the faces that label them.
The second makes the quotient simplicial. Properness of the quotient
map is used for local finiteness.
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


namespace Motion

open Nested Descent

variable {G : Subgroup (Equiv.Perm ι)} {Y : Type} {q : X → Y}
    {T : Triangulation X ι} {U : Triangulation X (Finset ι)}

structure Permutes (T : Triangulation X ι) (q : X → Y) (G : Subgroup (Equiv.Perm ι)) : Prop where
  lifts : ∀ e ∈ G, ∀ x : X, ∃ y, move e (T.homeomorph x).val = (T.homeomorph y).val
  orbit : ∀ x y, q x = q y ↔ ∃ e ∈ G, move e (T.homeomorph x).val = (T.homeomorph y).val

def onFaces (ι : Type) : Equiv.Perm ι →* Equiv.Perm (Finset ι) where
  toFun := lift
  map_one' := Equiv.ext lift_one
  map_mul' e d := Equiv.ext (lift_mul e d)

theorem equivariant (h : Subdivides T U) (e : Equiv.Perm ι) (x y : X) :
    move (lift e) (U.homeomorph x).val = (U.homeomorph y).val ↔
      move e (T.homeomorph x).val = (T.homeomorph y).val := by
  obtain ⟨σ,_,hw⟩ := exists_face (U.homeomorph x).property
  obtain ⟨τ,_,hz⟩ := exists_face (U.homeomorph y).property
  obtain ⟨hc,hx⟩ := h _ _ hw
  obtain ⟨kc,hy⟩ := h _ _ hz
  rw [← hx,← hy,← mean_move]
  constructor
  · intro he
    have ht := move_carried (lift e) hw
    rw [he] at ht
    rw [he,show lift (lift e) σ = τ from ht.unique hz]
  exact unique (lift_chain e hc) kc (move_closed (lift e) hw.1) hz.1

theorem Permutes.once (a : Permutes T q G) (h : Subdivides T U) : Acts U q (G.map (onFaces ι)) := by
  constructor
  · rintro _ ⟨e,he,rfl⟩ x
    obtain ⟨y,hy⟩ := a.lifts e he x
    exact ⟨y,(equivariant h e x y).mpr hy⟩
  · intro x y
    rw [a.orbit]
    constructor
    · rintro ⟨e,he,hy⟩
      exact ⟨_,⟨e,he,rfl⟩,(equivariant h e x y).mpr hy⟩
    rintro ⟨_,⟨e,he,rfl⟩,hy⟩
    exact ⟨e,he,(equivariant h e x y).mp hy⟩
  rintro σ hσ _ ⟨e,_,rfl⟩ s hs he
  have hn := (U.complex.isRelLowerSet_faces hσ).1
  let p : realization U.complex := ⟨_,σ,hσ,barycenter_mem σ hn⟩
  have hc : Carried (U.homeomorph (U.homeomorph.symm p)).val σ := by
    rw [Homeomorph.apply_symm_apply]
    exact ⟨barycenter_mem σ hn,fun _ ht => barycenter_pos hn ht⟩
  have hx := (h _ _ hc).1
  exact Finset.eq_of_subset_of_card_le (hx.sub he hs (lift_card e s).le) (lift_card e s).ge

variable [TopologicalSpace Y] [T2Space Y] [WeaklyLocallyCompactSpace Y] [T2Space X]

theorem Acts.lift_shared (a : Acts T q G) (hp : IsProperMap q) (ho : Surjective q) :
    ∃ V : Triangulation Y (Set (Finset ι)),
      ∀ x y, Shared V (q x) (q y) → ∃ u, q x = q u ∧ Shared T u y := by
  obtain ⟨U,hU⟩ := subdivision T
  have hc := a.criterion hU
  obtain ⟨V,hV⟩ := hc.descend hp ho
  refine ⟨V,?_⟩
  rintro x y ⟨s,hs,ht⟩
  obtain ⟨σ,_,hw⟩ := exists_face (U.homeomorph x).property
  obtain ⟨τ,_,hz⟩ := exists_face (U.homeomorph y).property
  have he := ((hc.carried hV hw).unique hs).trans (ht.unique (hc.carried hV hz))
  exact a.align_supports hU hw hz he

theorem Permutes.quotient (a : Permutes T q G) (hp : IsProperMap q) (ho : Surjective q) :
    ∃ V : Triangulation Y (Set (Finset (Finset ι))),
      ∀ B : Set Y, OnFaces T (q ⁻¹' B) → OnFaces V B := by
  obtain ⟨U,hu⟩ := subdivision T
  obtain ⟨V,hv⟩ := (a.once hu).quotient hp ho
  exact ⟨V,fun _ hb => hv _ ⟨hb.closed,fun h => hb.shared (hu.shared h)⟩⟩

end Motion
end ANNS.ChapterIII.Triangulations
