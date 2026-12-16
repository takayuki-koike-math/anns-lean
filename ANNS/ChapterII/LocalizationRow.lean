module

public import ANNS.ChapterII.OpenDerivedGlobal
public import ANNS.ChapterII.LocalCohomologyNatural
public import ANNS.ChapterII.CompactSequenceNaturality
public import ANNS.ChapterII.SupportChangeCompare

/-! # ANNS II.3.71–72. A linear row for the closed complement of an open set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.Localization

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X) (F : SheafOfModules.{u} R) {U V : Opens X}

open HomologicalComplex ResolutionCycles
open OpenDerived (evaluate intrinsic restrictGlobal asComplex out outGlobal global_out
  localIso coeffResolution)
open MayerVietoris (underlying)
open LocalSequence (off supportGroups)
open DerivedSquare (classIso)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

abbrev Γ := SheafOfModules.evaluation.{u} R (op ⊤)

def restrictSections : Γ R ⟶ evaluate R W :=
  (CategoryTheory.Functor.rightUnitor _).inv ≫ CategoryTheory.Functor.whiskerLeft (Γ R)
    (ModuleCat.restrictScalarsId' _ (OpenDerived.globalScalars_id R)).inv ≫
      OpenDerived.restriction R le_top

variable (K : CochainComplex (SheafOfModules.{u} R) ℕ)

abbrev inclusion := DerivedChange.cochain (discardSupport R (off W)) K
abbrev restriction := DerivedChange.cochain (restrictSections R W) K

def row := ShortComplex.mk (inclusion R W K) (restriction R W K) (by
  ext n : 1
  apply ModuleCat.hom_ext
  ext x
  exact ConcreteCategory.congr_hom (LocalSequence.zero R W (K.X n)) x)

theorem row_exact (h : (LocalSequence.seq R W K).ShortExact) :
    (row R W K).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  let T := (row R W K).map (eval _ _ i)
  let P := underlying R ⊤
  have hm : (T.map P).ShortExact := h.map_of_exact (eval _ _ i)
  have h₁ : Mono (P.map T.f) := hm.mono_f
  have h₂ : Epi (P.map T.g) := hm.epi_g
  exact ShortComplex.ShortExact.mk' ((T.exact_map_iff_of_faithful P).mp hm.exact)
    ((ModuleCat.mono_iff_injective T.f).mpr ((AddCommGrpCat.mono_iff_injective _).mp h₁))
    ((ModuleCat.epi_iff_surjective T.g).mpr ((AddCommGrpCat.epi_iff_surjective _).mp h₂))

theorem forget_δ (h : (LocalSequence.seq R W K).ShortExact) (q : ℕ) :
    h.δ q (q+1) rfl ≫
      (classIso (underlying R ⊤) (applied (gamma R (off W)) K) (q+1)).hom =
    (classIso (underlying R ⊤) (asComplex R W K) q).hom ≫
      (underlying R ⊤).map ((row_exact R W K h).δ q (q+1) rfl) :=
  DerivedSquare.map_boundary (underlying R ⊤) (row_exact R W K h) q

end ANNS.ChapterII.SheafModules.Localization
