module

public import ANNS.ChapterII.SupportedSections

/-! # ANNS II.3.70. Removing the part of a lift outside the prescribed support -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

variable (S : Supports X) (F : SheafOfModules.{u} R)

/-- Extend along the complement of a support, allowing a larger support
where the choice of extension is immaterial. -/
def ExtendsOff : Prop :=
  ∀ K ∈ S.sets, ∀ a : Family R F, (rule R F).Along Kᶜ a →
    ∃ L ∈ S.sets, K ⊆ L ∧ ∃ t : Sec R F ⊤, ∀ x ∉ L, family R F t x = a x

theorem flabby_off (hf : IsFlabby R F) : ExtendsOff R S F := by
  intro K hk a ha
  let U : Opens X := ⟨Kᶜ,(S.closed hk).isOpen_compl⟩
  have hv (x : X) (hx : x ∈ U) : (rule R F).valid x a := by
    obtain ⟨r,hr,he⟩ := ha x hx
    apply (rule R F).congr hr
    filter_upwards [U.isOpen.mem_nhds hx,he] with y hy he'
    exact he' hy
  obtain ⟨s,hs⟩ := realize R F a hv
  obtain ⟨t,ht⟩ := (isFlabby_iff_restrictions_surjective R F).mp hf ⊤ U le_top s
  refine ⟨K,hk,Set.Subset.refl _,t,fun x hx ↦ ?_⟩
  rw [family_eq R F t x trivial]
  exact (germ_res R F (homOfLE le_top) t x (show x ∈ U from hx)).symm.trans
    ((congrArg (fun z : Sec R F U ↦ germAt R F z x hx) ht).trans
      ((family_eq R F s x hx).symm.trans (hs x hx)))

theorem soft_off [ParacompactSpace X] [T2Space X] (hs : S.Enlarges) (hf : IsSoft R F) :
    ExtendsOff R S F := by
  intro K hk a ha
  obtain ⟨L,hl,h⟩ := hs K hk
  have h₁ : (interior L)ᶜ ⊆ Kᶜ := Set.compl_subset_compl.mpr h
  obtain ⟨t,ht⟩ := soft_extend R F hf isOpen_interior.isClosed_compl
    (ha.restrict (r := a) h₁ (fun _ _ ↦ rfl))
  exact ⟨L,hl,h.trans interior_subset,t,fun x hx ↦ ht x (fun h ↦ hx (interior_subset h))⟩

variable {T : ShortComplex (SheafOfModules.{u} R)}

attribute [local instance] ANNS.ChapterII.sections_additive

theorem supported_surjective (h : T.ShortExact) (he : ExtendsOff R S T.X₁)
    (hs : Function.Surjective (T.g.val.app (op ⊤))) :
    Epi ((gamma R S).map T.g) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro z
  let s : supported R S T.X₃ := z
  obtain ⟨r,hr⟩ := hs s.val
  let K := supp R s.val
  have ha : (rule R T.X₂).Along Kᶜ (family R T.X₂ (U := ⊤) r) :=
    (rule R T.X₂).along_of_valid (fun x _ ↦ valid_family R T.X₂ _ x trivial)
  have hz (x : X) (hx : x ∈ Kᶜ) : mapFamily R T.g (family R T.X₂ (U := ⊤) r) x = 0 := by
    rw [mapFamily_eq R T.g r x trivial,hr]
    exact not_not.mp hx
  obtain ⟨a,h₁,h₂⟩ := kernel_along R h ha hz
  obtain ⟨L,hl,hkl,t,ht⟩ := he K s.property a h₁
  let b : Sec R T.X₂ ⊤ := T.f.val.app (op ⊤) t
  have hsup : supp R (r-b) ⊆ L := by
    intro x hx
    by_contra hn
    have eb : family R T.X₂ b x = family R T.X₂ (U := ⊤) r x :=
      (mapFamily_eq R T.f t x trivial).symm.trans
        ((congrArg (stalkMap R x T.f).hom (ht x hn)).trans (h₂ x (fun h ↦ hn (hkl h))))
    apply hx
    rw [family_eq R T.X₂ b x trivial,family_eq R _ r x trivial] at eb
    rw [family_eq R T.X₂ _ x trivial]
    exact (map_sub (TopCat.Presheaf.germ T.X₂.val.presheaf ⊤ x trivial).hom r b).trans
      (sub_eq_zero.mpr eb.symm)
  have hb : T.g.val.app (op ⊤) b = 0 :=
    (T.map (SheafOfModules.evaluation R (op ⊤))).moduleCat_zero_apply t
  refine ⟨(⟨r-b,S.smaller hl hsup (supp_closed R _)⟩ : supported R S T.X₂),Subtype.ext ?_⟩
  change (T.g.val.app (op ⊤)).hom (r-b) = s.val
  exact (map_sub _ r b).trans ((congrArg₂ (· - ·) hr hb).trans (sub_zero _))

end SheafModules

end ANNS.ChapterII
