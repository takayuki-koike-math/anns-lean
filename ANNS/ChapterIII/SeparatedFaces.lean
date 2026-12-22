module

public import ANNS.ChapterIII.FaceCell
public import ANNS.ChapterIII.StellarMark

/-! # Choosing one stellar center in each maximal face

We require that two intersecting faces meet at most one marked point
between them. A face with a marked point uses that point as center.
Otherwise use its barycenter. Centers of adjacent maximal faces agree
whenever either center belongs to both faces.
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


def Small (T : Triangulation X ι) (S : Set X) : Prop :=
  ∀ s t : T.complex.faces, ∀ x ∈ S, ∀ y ∈ S, x ∈ patch T s.val → y ∈ patch T t.val →
    (patch T s.val ∩ patch T t.val).Nonempty → x = y

abbrev MaxFace (T : Triangulation X ι) :=
  {s : T.complex.faces // ∀ t : T.complex.faces, s.val ⊆ t.val → s = t}

def tile (s : MaxFace T) := patch T s.val.val

theorem in_tile (T : Triangulation X ι) (x : X) : ∃ s : MaxFace T, x ∈ tile s := by
  let F := {s : T.complex.faces | x ∈ patch T s.val}
  have hf : F.Finite := T.locallyFinite.point_finite (T.homeomorph x)
  have hn : F.Nonempty := by
    obtain ⟨s,hs,hx⟩ := (T.homeomorph x).property
    exact ⟨⟨s,hs⟩,hx⟩
  obtain ⟨s,hs,hmax⟩ := Set.exists_max_image F (fun s => s.val.card) hf hn
  exact ⟨⟨s,fun t h => Subtype.ext (Finset.eq_of_subset_of_card_le h
    (hmax t (closedFace_mono h hs)))⟩,hs⟩

theorem locally_finite (T : Triangulation X ι) : LocallyFinite (tile (T := T)) :=
  (T.locallyFinite.preimage_continuous T.homeomorph.continuous).comp_injective
    Subtype.val_injective

structure Center (S : Set X) (s : MaxFace T) where
  point : X
  mem : point ∈ tile s
  marks : ∀ x ∈ S, x ∈ tile s → point = x
  carrier : Finset ι
  carried : Carried (T.homeomorph point).val carrier
  full : point ∉ S → carrier = s.val.val

theorem center_exists (hs : Small T S) (s : MaxFace T) : Nonempty (Center S s) := by
  by_cases hm : (S ∩ tile s).Nonempty
  · obtain ⟨p,hp,hq⟩ := hm
    obtain ⟨u,_,hu⟩ := carrier_exists hq
    exact ⟨p,hq,fun x hx hy => hs s.val s.val p hp x hx hq hy ⟨p,hq,hq⟩,
      u,hu,fun h => (h hp).elim⟩
  have hn := (T.complex.isRelLowerSet_faces s.val.property).1
  let z : closedFace s.val.val := ⟨_,barycenter_mem _ hn⟩
  let p := (coords T s.val.property).symm z
  have he : (T.homeomorph p.val).val = barycenter s.val.val :=
    congrArg Subtype.val ((coords T s.val.property).apply_symm_apply z)
  refine ⟨p.val,p.property,fun x hx hy => (hm ⟨x,hx,hy⟩).elim,s.val.val,?_,fun _ => rfl⟩
  rw [he]
  exact ⟨barycenter_mem _ hn,fun _ hi => barycenter_pos hn hi⟩

def center (hs : Small T S) (s : MaxFace T) := Classical.choice (center_exists hs s)

theorem coincide (hs : Small T S) {s t : MaxFace T}
    (h : (center hs s).point ∈ tile t) : (center hs s).point = (center hs t).point := by
  by_cases hm : (center hs s).point ∈ S
  · exact ((center hs t).marks _ hm h).symm
  have he := (center hs s).carried.mono h
  rw [(center hs s).full hm] at he
  exact congrArg (fun u => (center hs u).point) (Subtype.ext (s.property _ he))

theorem no_mark_overlap (hs : Small T S) {s t : MaxFace T} {x : X}
    (hx : x ∈ tile s) (hy : x ∈ tile t) (he : (center hs s).point ≠ (center hs t).point) :
    Stellar.height (center hs s).carried (T.homeomorph x).val = 0 := by
  have h := Stellar.height_nonneg (center hs s).carried hx
  refine h.eq_or_lt.elim Eq.symm ?_
  intro hp
  exact (he (coincide hs (closedFace_mono
    (Stellar.support_subset (center hs s).carried hy hp) (center hs s).carried.1))).elim

end Simultaneous
end ANNS.ChapterIII.Triangulations
