module

public import ANNS.ChapterII.AcyclicSupports
public import ANNS.ChapterII.MVFunctoriality

/-! # ANNS II.3.71. Local cohomology as the kernel of restriction on injective resolutions -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace LocalSequence

open MayerVietoris HomologicalComplex

variable (S : Supports X) (U : Opens X)

abbrev off : Supports X := Supports.inSet (U : Set X)ᶜ

abbrev supportedAb := gamma R S ⋙ underlying R ⊤

def inclusion : supportedAb R S ⟶ sections R ⊤ where
  app F := AddCommGrpCat.ofHom (supported R S F).subtype.toAddMonoidHom
  naturality := fun _ _ _ ↦ rfl

theorem off_iff (F : SheafOfModules.{u} R) (s : Sec R F ⊤) :
    s ∈ supported R (off U) F ↔ res R F (le_top : U ≤ ⊤) s = 0 := by
  constructor
  · intro h
    have hs : supp R s ⊆ (U : Set X)ᶜ := h.2
    apply sec_ext R F
    intro x hx
    rw [res_germ R F _ s hx,family_eq R F 0 x hx]
    have he : family R F s x = 0 := not_not.mp (fun k ↦ hs k hx)
    exact he.trans (map_zero (TopCat.Presheaf.germ F.val.presheaf U x hx).hom).symm
  · intro e
    refine ⟨supp_closed R _,fun x hx hu ↦ ?_⟩
    apply hx
    rw [← res_germ R F le_top s hu,e,family_eq R F 0 x hu]
    exact map_zero (TopCat.Presheaf.germ F.val.presheaf U x hu).hom

theorem zero (F : SheafOfModules.{u} R) :
    (inclusion R (off U)).app F ≫ (restriction R (le_top : U ≤ ⊤)).app F = 0 := by
  ext s
  exact (off_iff R U F _).mp (show supported R (off U) F from s).property

def localRow (F : SheafOfModules.{u} R) :=
  ShortComplex.mk ((inclusion R (off U)).app F) ((restriction R (le_top : U ≤ ⊤)).app F)
    (zero R U F)

theorem row_exact {F : SheafOfModules.{u} R} (h : IsFlabby R F) :
    (localRow R U F).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).mpr ?_)
    ((AddCommGrpCat.mono_iff_injective _).mpr (fun _ _ he ↦ Subtype.ext he))
    ((AddCommGrpCat.epi_iff_surjective _).mpr
      ((isFlabby_iff_restrictions_surjective R F).mp h _ _ le_top))
  intro s hs
  exact ⟨(⟨s,(off_iff R U F s).mpr hs⟩ : supported R (off U) F),rfl⟩

variable (K : CochainComplex (SheafOfModules.{u} R) ℕ)

abbrev supportedComplex := ((supportedAb R S).mapHomologicalComplex _).obj K

def includeComplex : supportedComplex R S K ⟶ onOpen R K ⊤ :=
  ((inclusion R S).mapHomologicalComplex _).app K

def seq := ShortComplex.mk (includeComplex R (off U) K)
    (restrictComplex R K (le_top : U ≤ ⊤)) (by
      ext n : 1
      exact zero R U (K.X n))

theorem seq_exact (hf : ∀ i, IsFlabby R (K.X i)) : (seq R U K).ShortExact :=
  (shortExact_iff_degreewise_shortExact _).mpr fun n ↦ row_exact R U (hf n)

end LocalSequence

end SheafModules

end ANNS.ChapterII
