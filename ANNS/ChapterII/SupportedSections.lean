module

public import ANNS.ChapterII.SupportFamilies
public import ANNS.ChapterII.ExactnessCriteria

/-! # ANNS II.3.69. The left exact functor of sections with supports -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

variable {F G : SheafOfModules.{u} R} (f : F ⟶ G)

theorem supp_image (s : Sec R F ⊤) :
    supp R (f.val.app (op ⊤) s) ⊆ supp R s := by
  intro x hx h
  apply hx
  rw [← mapFamily_eq R f s x trivial,mapFamily,h,map_zero]

theorem supp_mono [Mono f] (s : Sec R F ⊤) :
    supp R (f.val.app (op ⊤) s) = supp R s := by
  refine Set.Subset.antisymm (supp_image R f s) ?_
  intro x hx h
  apply hx
  rw [← mapFamily_eq R f s x trivial,mapFamily] at h
  exact (mono_iff_injective_stalkMap f).mp inferInstance x
    (h.trans (map_zero (stalkMap R x f).hom).symm)

variable (S : Supports X)

def supportedMap : supported R S F →ₗ[R.obj.obj (op ⊤)] supported R S G where
  toFun s := ⟨f.val.app (op ⊤) s.val,S.smaller s.property (supp_image R f s.val) (supp_closed R _)⟩
  map_add' _ _ := Subtype.ext (map_add (f.val.app (op ⊤)).hom _ _)
  map_smul' _ _ := Subtype.ext (map_smul (f.val.app (op ⊤)).hom _ _)

def gamma : SheafOfModules.{u} R ⥤ ModuleCat (R.obj.obj (op ⊤)) where
  obj A := ModuleCat.of _ (supported R S A)
  map φ := ModuleCat.ofHom (supportedMap R φ S)
  map_id _ := rfl
  map_comp _ _ := rfl

instance gamma_additive : (gamma R S).Additive where
  map_add := by
    intro A B p q
    apply ModuleCat.hom_ext
    ext x
    rfl

attribute [local instance] ANNS.ChapterII.sections_additive

theorem lemma_3_69 : PreservesFiniteLimits (gamma R S) := by
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
  intro T h
  have hm := h.mono_f
  have h₁ := (mono_iff_sections_injective R T.f).mp hm ⊤
  have he := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (SheafOfModules.evaluation R (op ⊤))).mp inferInstance T h
  constructor
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro z hz
    let s : supported R S T.X₂ := z
    have hs : T.g.val.app (op ⊤) s.val = 0 :=
      congrArg (fun t : supported R S T.X₃ ↦ t.val) hz
    obtain ⟨t,ht⟩ := (ShortComplex.moduleCat_exact_iff _).mp he.1 s.val hs
    have ht' : T.f.val.app (op ⊤) t = s.val := ht
    have htS : supp R (F := T.X₁) t ∈ S.sets := by
      rw [← supp_mono R T.f t,ht']
      exact s.property
    exact ⟨(⟨t,htS⟩ : supported R S T.X₁),Subtype.ext ht'⟩
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro a b hab
    exact Subtype.ext (h₁ (congrArg (fun z : supported R S T.X₂ ↦ z.val) hab))

attribute [local instance] lemma_3_69

def cohomologyWithSupports (n : ℕ) := (gamma R S).rightDerived n

def support_zero : cohomologyWithSupports R S 0 ≅ gamma R S :=
  (gamma R S).rightDerivedZeroIsoSelf

abbrev localCohomology (Z : Set X) (n : ℕ) :=
  cohomologyWithSupports R (Supports.inSet Z) n

abbrev compactCohomology [T2Space X] (n : ℕ) :=
  cohomologyWithSupports R (Supports.compact X) n

end SheafModules

end ANNS.ChapterII
