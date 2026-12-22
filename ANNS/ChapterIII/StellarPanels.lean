module

public import ANNS.ChapterIII.StellarFibers
public import ANNS.ChapterIII.PanelFiniteness

/-! # Simultaneous subdivision and identification in separated faces -/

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


open Stellar PanelGluing

def facets (hs : Small T S) (s : MaxFace T) : Set (Finset (Option ι)) :=
  {u | u.Nonempty ∧ (∃ j ∈ (center hs s).carrier, some j ∉ u) ∧
    u ⊆ Finset.insertNone s.val.val}

theorem facets_finite (hs : Small T S) (s : MaxFace T) : Finite (facets hs s) :=
  ((Finset.insertNone s.val.val).powerset.finite_toSet.subset
    (show facets hs s ⊆ _ from fun _ h => Finset.mem_powerset.mpr h.2.2)).to_subtype

abbrev Piece (hs : Small T S) := Σ s : MaxFace T, ↥(facets hs s)

variable (hs : Small T S) (a : Piece hs)

abbrev param (a : Piece hs) := ↥(closedFace a.2.val)

def toFace (z : param hs a) : closedFace a.1.val.val :=
  ⟨_,collapses (center hs a.1).carried z.property a.2.property.2.2
    (fun _ => (center hs a.1).carried.mono (center hs a.1).mem)⟩

def original (z : param hs a) : X :=
  ((coords T a.1.val.property).symm (toFace hs a z)).val

theorem original_mem (z : param hs a) : original hs a z ∈ tile a.1 :=
  ((coords T a.1.val.property).symm (toFace hs a z)).property

theorem continuous_original : Continuous (original hs a) := by
  have ht : Continuous (toFace hs a) :=
    ((continuous_collapse _).comp continuous_subtypeVal).subtype_mk _
  exact continuous_subtypeVal.comp ((coords T a.1.val.property).symm.continuous.comp ht)

theorem original_coord (z : param hs a) :
    (T.homeomorph (original hs a z)).val =
      collapse (T.homeomorph (center hs a.1).point).val z.val :=
  congrArg Subtype.val ((coords T a.1.val.property).apply_symm_apply (toFace hs a z))

theorem encoded (f : X → Y) (z : param hs a) :
    encode hs f a.1 (original hs a z) =
      shift (f (center hs a.1).point) z.val := by
  rw [encode,original_coord]
  have hm : z.val ∈ realization (subdivision T.complex (center hs a.1).carrier) :=
    ⟨_,⟨a.2.property.1,a.2.property.2.1,_,a.1.val.property,a.2.property.2.2,
      fun _ => (center hs a.1).carried.mono (center hs a.1).mem⟩,z.property⟩
  rw [lift_collapse _ hm]

theorem orig_cover (x : X) : ∃ a, ∃ z : param hs a, original hs a z = x := by
  obtain ⟨s,hx⟩ := in_tile T x
  let c := center hs s
  obtain ⟨u,hu,hc⟩ := carrier_exists (lift_closed c.carried hx)
  obtain ⟨i,hi,he⟩ := attains c.carried (T.homeomorph x).val
  have hv : u ∈ facets hs s :=
    ⟨hc.nonempty,⟨i,hi,fun h => (hc.2 _ h).ne' (by rw [Stellar.lift,he,sub_self])⟩,hu⟩
  let b : Piece hs := ⟨s,u,hv⟩
  let z : param hs b := ⟨_,hc.1⟩
  refine ⟨b,z,T.homeomorph.injective (Subtype.ext ?_)⟩
  rw [original_coord]
  exact collapse_lift c.carried _

variable [TopologicalSpace Y] [T2Space Y] [WeaklyLocallyCompactSpace Y]

include hs in
theorem triangulate (f : X → Y) (hp : IsProperMap f) (ho : Surjective f)
    (hc : ∀ x y, f x = f y → x ≠ y → x ∈ S) :
    ∃ U : Triangulation Y (ι ⊕ Y),
      (∀ s : U.complex.faces, ∃ t : T.complex.faces, patch U s.val ⊆ f '' patch T t.val) ∧
      ∀ x ∈ S,
      (U.homeomorph (f x)).val ∈ closedFace {Sum.inr (f x)} := by
  let I : MaxFace T → Type := fun s => ↥(facets hs s)
  let : ∀ s, Finite (I s) := facets_finite hs
  let : ∀ a, CompactSpace (param hs a) := fun a =>
    isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace _)
  let label (a : Piece hs) := f (center hs a.1).point
  let w := fun (a : Piece hs) (z : param hs a) => shift (label a) z.val
  let g := fun a => f ∘ original hs a
  have hl : LocallyFinite (fun a => range (g a)) := by
    refine finite_over (J := I) (proper_image (locally_finite T) hp) ?_
    rintro a _ ⟨z,rfl⟩
    exact ⟨_,original_mem hs a z,rfl⟩
  have he (a b : Piece hs) (z : param hs a) (v : param hs b) :
      g a z = g b v ↔ w a z = w b v := by
    simpa only [encoded,g,w,label,Function.comp_apply] using same_fibers hs f hc
      (original_mem hs a z) (original_mem hs b v)
  have hcov (y : Y) : ∃ a z, g a z = y := by
    obtain ⟨x,rfl⟩ := ho y
    obtain ⟨a,z,rfl⟩ := orig_cover hs x
    exact ⟨a,z,rfl⟩
  obtain ⟨U,hU,hu⟩ := assemble (D := param hs) (fun a => a.2.val.map (slot (label a)))
    w (fun _ => (continuous_shift _).comp continuous_subtypeVal) (fun _ => shift_range _ _)
    g (fun a => hp.continuous.comp (continuous_original hs a)) hl hcov he
  refine ⟨U,?_,?_⟩
  · intro s
    have hm := (congrArg (fun K : PreAbstractSimplicialComplex (ι ⊕ Y) => s.val ∈ K.faces)
      hU).mp s.property
    obtain ⟨a,ha⟩ := hm.2
    refine ⟨a.1.val,?_⟩
    intro y hy
    have h := closedFace_mono ha hy
    rw [← shift_range] at h
    obtain ⟨z,hz⟩ := h
    exact ⟨_,original_mem hs a z,U.homeomorph.injective (Subtype.ext ((hu a z).trans hz))⟩
  intro x hx
  obtain ⟨a,z,rfl⟩ := orig_cover hs x
  rw [show f (original hs a z) = g a z from rfl,hu]
  unfold w label
  rw [← encoded]
  exact marked_value hs f (original_mem hs a z) hx

end Simultaneous
end ANNS.ChapterIII.Triangulations
