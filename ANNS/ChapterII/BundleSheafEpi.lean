module

public import ANNS.ChapterII.BundleSheafColumns

/-! # ANNS II.3.108. Surjectivity on fibres is equivalent to the section-sheaf epimorphism condition. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleSections

open Descent.Frame InternalHom
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S}
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]

variable {P : Regular B V} {Q : Regular B W}
open scoped Classical

namespace Compatible
variable {b : Family V W} (hb : Compatible P Q b)
    (hp : Framed P) (hq : Framed Q)

include hp hq in
theorem local_surjectivity (x : S) (hx : x ∈ T) (hs : Function.Surjective (b x)) :
    ∃ D : Opens S, D ≤ T ∧ x ∈ D ∧ Function.Surjective (hb.onSections D) := by
  obtain ⟨U,hu,I,hI,⟨e⟩⟩ := hq x
  let := Fintype.ofFinite I
  choose v hv using fun j ↦ hs (Q.ev (e.basis le_rfl j) ⟨x,hu⟩)
  obtain ⟨R,k,hr,r,hr'⟩ := hp.simultaneous x (show x ∈ T ⊓ U from ⟨hx,hu⟩) v
  let l := k.trans (inf_le_right : T ⊓ U ≤ U)
  have hid := hb.columns_identity e l r ⟨x,hr⟩ (fun j ↦
    (congrArg (b x) (hr' j)).trans (hv j))
  obtain ⟨D,w,hd,hm⟩ := matrix_near ⟨x,hr⟩ (hb.columns e l r) hid
  refine ⟨D,w.trans (k.trans inf_le_left),hd,
    hb.surjective_of_columns e (w.trans l) (fun j ↦ resM w (r j)) ?_⟩
  rw [hb.columns_res]
  exact hm

include hp hq in
theorem epi (hs : ∀ x, Function.Surjective (b x)) : Epi hb.map := by
  apply (SheafModules.epi_iff_local_lifting _ _).mpr
  intro T s x hx
  obtain ⟨D,k,hd,h⟩ := hb.local_surjectivity hp hq x hx (hs x)
  obtain ⟨t,ht⟩ := h (resM k s)
  exact ⟨D,k,⟨t,ht⟩,hd⟩

include hq in
theorem surjective_of_epi [Epi hb.map] (x : S) : Function.Surjective (b x) := by
  intro v
  obtain ⟨T,hx,s,hs⟩ := hq.enough x v
  obtain ⟨D,k,r,hd,hr⟩ := SheafModules.local_lift_of_epi _ hb.map T s x hx
  refine ⟨P.ev r ⟨x,hd⟩,(hb.map_apply r ⟨x,hd⟩).symm.trans ?_⟩
  exact (congrArg (fun z ↦ Q.ev z ⟨x,hd⟩) hr).trans hs

include hp hq in
theorem epi_iff : Epi hb.map ↔ ∀ x, Function.Surjective (b x) :=
  ⟨fun _ ↦ hb.surjective_of_epi hq, hb.epi hp hq⟩

end Compatible

end ANNS.ChapterII.Ringed.BundleSections
