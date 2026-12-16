module

public import ANNS.ChapterII.CompactFlabbySplit

/-! # ANNS II.3.74. Two extensions from the intersection and the difference on the union -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace CompactMV

open HomologicalComplex
open MayerVietoris (signed signed_map signed_shortExact_of_pair resolution_flabby liftMap)

variable [T2Space X] {U V W : Opens X}

abbrev sections (U : Opens X) := LocalSequence.supportedAb R (withinOpen U)

theorem cs_le (i : U ≤ V) (F : SheafOfModules.{u} R) : CS R F U ≤ CS R F V :=
  fun _ h ↦ ⟨h.1,h.2.trans i⟩

def extension (i : U ≤ V) : sections R U ⟶ sections R V where
  app F := AddCommGrpCat.ofHom (Submodule.inclusion (cs_le R i F)).toAddMonoidHom
  naturality := fun _ _ _ ↦ rfl

variable (F : SheafOfModules.{u} R)

def row (U V : Opens X) : ShortComplex AddCommGrpCat.{u} :=
  signed ((extension R (inf_le_left : U ⊓ V ≤ U)).app F)
    ((extension R (inf_le_right : U ⊓ V ≤ V)).app F)
    ((extension R (le_top : U ≤ ⊤)).app F) ((extension R (le_top : V ≤ ⊤)).app F) rfl

theorem row_split (h : ∀ s : CS R F ⊤, ∃ u : CS R F U, ∃ v : CS R F V, u.val - v.val = s.val) :
    (row R F U V).ShortExact := by
  refine signed_shortExact_of_pair _ _ _ _ _ ?_ ?_ ?_
  · intro a b e _
    exact Subtype.ext (congrArg (fun v : CS R F U ↦ v.val) e)
  · intro u v he
    let a : CS R F U := u
    let b : CS R F V := v
    have e : a.val = b.val := congrArg (fun v : CS R F ⊤ ↦ v.val) he
    have hv : supp R a.val ⊆ V := by rw [e]; exact b.property.2
    exact ⟨(⟨a.val,a.property.1,fun _ hx ↦ ⟨a.property.2 hx,hv hx⟩⟩ : CS R F (U ⊓ V)),
      rfl,Subtype.ext e⟩
  · intro s
    obtain ⟨u,v,he⟩ := h s
    exact ⟨u,v,Subtype.ext he⟩

variable (K : CochainComplex (SheafOfModules.{u} R) ℕ)

abbrev onOpen (U : Opens X) := LocalSequence.supportedComplex R (withinOpen U) K

def extendComplex (i : U ≤ V) : onOpen R K U ⟶ onOpen R K V :=
  ((extension R i).mapHomologicalComplex _).app K

def mv (U V : Opens X) : ShortComplex (CochainComplex AddCommGrpCat.{u} ℕ) :=
  signed (extendComplex R K (inf_le_left : U ⊓ V ≤ U))
    (extendComplex R K (inf_le_right : U ⊓ V ≤ V))
    (extendComplex R K (le_top : U ≤ ⊤)) (extendComplex R K (le_top : V ≤ ⊤))
    (by ext n : 1; rfl)

theorem exact_from_rows (hr : ∀ i, (row R (K.X i) U V).ShortExact) :
    (mv R K U V).ShortExact := by
  apply (shortExact_iff_degreewise_shortExact _).mpr
  intro i
  let T := HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℕ) i
  unfold mv
  refine (ShortComplex.shortExact_iff_of_iso (signed_map T _ _ _ _ _)).mpr ?_
  exact hr i

theorem mv_shortExact [LocallyCompactSpace X] (h : U ⊔ V = ⊤) (hf : ∀ i, IsFlabby R (K.X i)) :
    (mv R K U V).ShortExact :=
  exact_from_rows R K (fun i ↦ row_split R _ (split_flabby R _ h (hf i)))

end CompactMV

end SheafModules

end ANNS.ChapterII
