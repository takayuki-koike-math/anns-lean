module

public import ANNS.ChapterII.CechRefinementHomotopy

/-! # ANNS II.3.76–77. A small filtered preorder of covers and arbitrary indexed families -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

variable {U : ι → Opens X} {V : κ → Opens X} {W : τ → Opens X}

variable (P : X.Presheaf AddCommGrpCat.{u})

@[simp] theorem onH_id (U : ι → Opens X) (n : ℕ) :
    onH P (.refl U) n = 𝟙 (H P U n) := by
  rw [onH,chain_id,HomologicalComplex.homologyMap_id]

theorem onH_comp (r : Refinement U V) (s : Refinement V W) (n : ℕ) :
    onH P (r.comp s) n = onH P r n ≫ onH P s n := by
  rw [onH,chain_comp,HomologicalComplex.homologyMap_comp]
  rfl

def changeIndex (r : Refinement U V) (s : Refinement V U) (n : ℕ) :
    H P U n ≅ H P V n where
  hom := onH P r n
  inv := onH P s n
  hom_inv_id := by rw [← onH_comp,independent P _ (.refl U),onH_id]
  inv_hom_id := by rw [← onH_comp,independent P _ (.refl V),onH_id]

/-- A cover with a small set of open members. Repeated indices in cochains remain allowed. -/
structure Cover (X : TopCat.{u}) where
  members : Set (Opens X)
  covers : ∀ x : X, ∃ A ∈ members, x ∈ A

namespace Cover

abbrev family (D : Cover X) : D.members → Opens X := Subtype.val

theorem total (D : Cover X) : iSup D.family = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨A,hA,hx⟩ := D.covers x
  exact Opens.mem_iSup.mpr ⟨⟨A,hA⟩,hx⟩

def ofFamily (U : ι → Opens X) (h : iSup U = ⊤) : Cover X where
  members := Set.range U
  covers x := by
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show x ∈ iSup U by rw [h]; trivial)
    exact ⟨_,Set.mem_range_self i,hi⟩

def toFamily (h : iSup U = ⊤) : Refinement (ofFamily U h).family U :=
  ⟨fun i ↦ ⟨U i, Set.mem_range_self i⟩, fun _ ↦ le_rfl⟩

def fromFamily (h : iSup U = ⊤) : Refinement U (ofFamily U h).family where
  index j := Classical.choose (show j.val ∈ Set.range U from j.property)
  le j := le_of_eq (Classical.choose_spec (show j.val ∈ Set.range U from j.property)).symm

def indexedIso (h : iSup U = ⊤) (n : ℕ) : H P U n ≅ H P (ofFamily U h).family n :=
  changeIndex P (fromFamily h) (toFamily h) n

instance : Preorder (Cover X) where
  le D E := Nonempty (Refinement D.family E.family)
  le_refl _ := ⟨.refl _⟩
  le_trans _ _ _ := fun ⟨r⟩ ⟨s⟩ ↦ ⟨r.comp s⟩

instance : Nonempty (Cover X) :=
  ⟨⟨{⊤},fun _ ↦ ⟨⊤,Set.mem_singleton _,trivial⟩⟩⟩

instance : IsDirectedOrder (Cover X) where
  directed D E := by
    let T : D.members × E.members → Opens X := fun i ↦ D.family i.1 ⊓ E.family i.2
    have h : iSup T = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨A,hA,hx⟩ := D.covers x
      obtain ⟨B,hB,hy⟩ := E.covers x
      exact Opens.mem_iSup.mpr ⟨(⟨A,hA⟩,⟨B,hB⟩),hx,hy⟩
    have r : Refinement D.family T := ⟨Prod.fst,fun _ ↦ inf_le_left⟩
    have s : Refinement E.family T := ⟨Prod.snd,fun _ ↦ inf_le_right⟩
    exact ⟨ofFamily T h,⟨r.comp (fromFamily h)⟩,⟨s.comp (fromFamily h)⟩⟩

theorem filtered (X : TopCat.{u}) : IsFiltered (Cover X) := inferInstance

end Cover

end OrderedCech

end ANNS.ChapterII
