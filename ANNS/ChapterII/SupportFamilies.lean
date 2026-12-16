module

public import ANNS.ChapterII.SoftRingModules

/-! # ANNS II.3.68. Families of supports and the submodule of supported sections -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- ANNS II.3.68. -/
structure Supports (X : TopCat.{u}) where
  sets : Set (Set X)
  nonempty : sets.Nonempty
  closed : ∀ {K}, K ∈ sets → IsClosed K
  union : ∀ {K L}, K ∈ sets → L ∈ sets → K ∪ L ∈ sets
  smaller : ∀ {K L}, K ∈ sets → L ⊆ K → IsClosed L → L ∈ sets

namespace Supports
variable (S : Supports X)

theorem empty : ∅ ∈ S.sets := by
  obtain ⟨K,hK⟩ := S.nonempty
  exact S.smaller hK (Set.empty_subset _) isClosed_empty

def inSet (Z : Set X) : Supports X where
  sets := {K | IsClosed K ∧ K ⊆ Z}
  nonempty := ⟨∅,isClosed_empty,Set.empty_subset _⟩
  closed h := h.1
  union h k := ⟨h.1.union k.1,Set.union_subset h.2 k.2⟩
  smaller h he hc := ⟨hc,he.trans h.2⟩

def compact (X : TopCat.{u}) [T2Space X] : Supports X where
  sets := {K | IsCompact K}
  nonempty := ⟨∅,isCompact_empty⟩
  closed h := IsCompact.isClosed h
  union h k := IsCompact.union h k
  smaller h he hc := IsCompact.of_isClosed_subset h hc he

def Enlarges : Prop := ∀ K ∈ S.sets, ∃ L ∈ S.sets, K ⊆ interior L

theorem compact_enlarges [T2Space X] [LocallyCompactSpace X] :
    (compact X).Enlarges := fun _ h ↦ exists_compact_superset h

end Supports

variable {F G : SheafOfModules.{u} R}

def supp (s : Sec R F ⊤) : Set X := {x | family R F s x ≠ 0}

theorem supp_closed (s : Sec R F ⊤) : IsClosed (supp R s) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have eq : family R F s x = 0 := not_not.mp hx
  filter_upwards [(rule R F).unique (valid_family R F s x trivial) (valid_zero R F x) eq] with y hy
  exact fun h ↦ h hy

theorem family_zero (F : SheafOfModules.{u} R) (x : X) :
    family R F (0 : Sec R F ⊤) x = 0 := by
  rw [family_eq R F _ x trivial]
  exact map_zero (TopCat.Presheaf.germ F.val.presheaf ⊤ x trivial).hom

theorem supp_sub (s t : Sec R F ⊤) : supp R (s-t) ⊆ supp R s ∪ supp R t := by
  intro x hx
  by_contra h
  have h₁ : family R F s x = 0 := not_not.mp (fun k ↦ h (Or.inl k))
  have h₂ : family R F t x = 0 := not_not.mp (fun k ↦ h (Or.inr k))
  apply hx
  have e : family R F (s-t) x = family R F s x - family R F t x := by
    rw [family_eq R F _ x trivial,family_eq R F s x trivial,family_eq R F t x trivial]
    exact map_sub (TopCat.Presheaf.germ F.val.presheaf ⊤ x trivial).hom s t
  rw [e,h₁,h₂,sub_zero]

def supported (S : Supports X) (F : SheafOfModules.{u} R) :
    Submodule (R.obj.obj (op ⊤)) (Sec R F ⊤) where
  carrier := {s | supp R s ∈ S.sets}
  zero_mem' := by
    apply S.smaller S.empty _ (supp_closed R _)
    exact fun x hx ↦ False.elim (hx (family_zero R F x))
  add_mem' := by
    intro s t hs ht
    refine S.smaller (S.union hs ht) ?_ (supp_closed R _)
    intro x hx
    by_contra h
    have h₁ : family R F s x = 0 := not_not.mp (fun k ↦ h (Or.inl k))
    have h₂ : family R F t x = 0 := not_not.mp (fun k ↦ h (Or.inr k))
    apply hx
    rw [family_eq R F _ x trivial]
    have e : germAt R F (s+t) x trivial =
        germAt R F s x trivial + germAt R F t x trivial :=
      map_add (TopCat.Presheaf.germ F.val.presheaf ⊤ x trivial).hom s t
    rw [e,← family_eq,← family_eq,h₁,h₂,zero_add]
  smul_mem' := by
    intro a s hs
    refine S.smaller hs ?_ (supp_closed R _)
    intro x hx h
    apply hx
    rw [family_eq R F _ x trivial]
    rw [family_eq R F s x trivial] at h
    exact (germ_hom_smul R x F.val ⊤ trivial a s).trans
      ((congrArg (_ • ·) h).trans (smul_zero _))

end SheafModules

end ANNS.ChapterII
