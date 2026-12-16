module

public import ANNS.ChapterII.ModuleGermRealization
public import Mathlib.Algebra.BigOperators.Finprod

/-! # ANNS II.3.62(ii,iii). Soft and fine module sheaves -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

variable (F : SheafOfModules.{u} R)

/-- Representatives in the neighborhood colimit. Two sections represent
the same element exactly when they agree on a smaller neighborhood. -/
def IsSoft : Prop :=
  ∀ (K : Set X), IsClosed K → ∀ (U : Opens X), K ⊆ U → ∀ s : Sec R F U,
    ∃ (t : Sec R F ⊤) (V : Opens X) (_ : K ⊆ V) (i : V ⟶ U),
      (F.val.map i.op s : Sec R F V) = (F.val.map (homOfLE (le_top : V ≤ ⊤)).op t : Sec R F V)

theorem soft_iff_germs :
    IsSoft R F ↔ ∀ (K : Set X), IsClosed K → ∀ (U : Opens X), K ⊆ U → ∀ s : Sec R F U,
      ∃ t : Sec R F ⊤, ∀ x ∈ K, family R F t x = family R F s x := by
  constructor
  · intro h K hk U hu s
    obtain ⟨t,V,hv,i,e⟩ := h K hk U hu s
    refine ⟨t,fun x hx ↦ ?_⟩
    rw [family_eq R F t x trivial, family_eq R F s x (hu hx)]
    exact (germ_res R F (homOfLE le_top) t x (hv hx)).symm.trans
      ((congrArg (fun z : Sec R F V ↦ germAt R F z x (hv hx)) e.symm).trans
        (germ_res R F i s x (hv hx)))
  · intro h K hk U hu s
    obtain ⟨t,ht⟩ := h K hk U hu s
    let V : Opens X := ⟨{x | x ∈ U ∧ family R F t x = family R F s x},by
      apply isOpen_iff_mem_nhds.mpr
      rintro x ⟨hx,he⟩
      exact Filter.Eventually.and (U.isOpen.mem_nhds hx)
        ((rule R F).unique (valid_family R F t x trivial) (valid_family R F s x hx) he)⟩
    let i : V ⟶ U := homOfLE (fun _ h ↦ h.1)
    refine ⟨t,V,fun x hx ↦ ⟨hu hx,ht x hx⟩,i,?_⟩
    apply TopCat.Presheaf.section_ext ((toTopSheaf R).obj F) V
    intro x hx
    have he : family R F t x = family R F s x := hx.2
    rw [family_eq R F t x trivial, family_eq R F s x (i.le hx)] at he
    exact (germ_res R F i s x hx).trans (he.symm.trans
      (germ_res R F (homOfLE le_top) t x hx).symm)

theorem flabby_soft (h : IsFlabby R F) : IsSoft R F := by
  intro K _ U hu s
  obtain ⟨t,ht⟩ := (isFlabby_iff_restrictions_surjective R F).mp h ⊤ U le_top s
  refine ⟨t,U,hu,𝟙 _,?_⟩
  exact (show (F.val.map (𝟙 U).op s : Sec R F U) = s from
    ConcreteCategory.congr_hom (F.val.presheaf.map_id (op U)) s).trans ht.symm

/-- Support is the closure of the set where the endomorphism on stalks
is nonzero. Outside it there is a neighborhood on which every stalk map vanishes. -/
def endSupport (e : F ⟶ F) : Set X := closure {x | stalkMap R x e ≠ 0}

/-- The locally finite sum is tested on all elements of all stalks. -/
def IsFine : Prop :=
  ∀ (ι : Type u) (U : ι → Opens X), LocallyFinite (fun i ↦ (U i : Set X)) →
    iSup U = ⊤ → ∃ e : ι → (F ⟶ F), (∀ i, endSupport R F (e i) ⊆ U i) ∧
      ∀ (x : X) (z : stalkObj R x F), (∑ᶠ i, (stalkMap R x (e i)).hom z) = z

theorem soft_extend [ParacompactSpace X] [T2Space X] (hf : IsSoft R F)
    {K : Set X} (hk : IsClosed K) {s : Family R F} (hs : (rule R F).Along K s) :
    ∃ t : Sec R F ⊤, ∀ x ∈ K, family R F t x = s x := by
  obtain ⟨U,hu,r,hr⟩ := closed_realize R F s hk hs
  obtain ⟨t,ht⟩ := (soft_iff_germs R F).mp hf K hk U hu r
  exact ⟨t,fun x hx ↦ (ht x hx).trans (hr x hx)⟩

end SheafModules

end ANNS.ChapterII
