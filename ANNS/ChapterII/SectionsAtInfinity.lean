module

public import ANNS.ChapterII.ComplementSections

/-! # ANNS II.3.72. Compact supports are exactly the kernel of restriction to infinity -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace CompactSequence

open MayerVietoris HomologicalComplex

variable [T2Space X]

open LocalSequence
variable (F : SheafOfModules.{u} R)

theorem germ_zero_iff (s : Sec R F ⊤) :
    (germ R).app F s = 0 ↔ IsCompact (supp R s) := by
  constructor
  · intro h
    rw [germ_eq R F ⊥,ConcreteCategory.comp_apply,← map_zero (colimit.ι (diagram R F) ⊥).hom] at h
    obtain ⟨K,i,j,he⟩ := Concrete.colimit_exists_of_rep_eq.{u,u,u} (diagram R F) _ _ h
    rw [map_zero] at he
    have hm : res R F (le_top : outside K ≤ ⊤) s = 0 := by
      rw [← show ((restriction R (le_top : outside K ≤ ⊤)).app F) s =
        res R F le_top s from rfl, ← restriction_comp R F le_top (reverse i)]
      exact he
    have hs := (off_iff R (outside K) F s).mpr hm
    exact K.isCompact.of_isClosed_subset (supp_closed R s)
      (fun x hx ↦ not_not.mp (show ¬ x ∉ K from hs.2 hx))
  · intro h
    let K : Compacts X := ⟨supp R s,h⟩
    have hm : s ∈ supported R (off (outside K)) F :=
      ⟨supp_closed R s,fun _ hx hn ↦ hn hx⟩
    have he : (restriction R (le_top : outside K ≤ ⊤)).app F s = 0 :=
      (off_iff R (outside K) F s).mp hm
    rw [germ_eq R F K,ConcreteCategory.comp_apply,he,map_zero]

theorem germ_epi (h : IsFlabby R F) : Epi ((germ R).app F) := by
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro y
  obtain ⟨K,z,rfl⟩ := Concrete.colimit_exists_rep (diagram R F) y
  obtain ⟨s,hs⟩ := (isFlabby_iff_restrictions_surjective R F).mp h ⊤ (outside K) le_top z
  have he : (restriction R (le_top : outside K ≤ ⊤)).app F s = z := hs
  refine ⟨s,?_⟩
  rw [germ_eq R F K,ConcreteCategory.comp_apply,he]
  rfl

theorem zero : (inclusion R (Supports.compact X)).app F ≫ (germ R).app F = 0 := by
  ext s
  exact (germ_zero_iff R F _).mpr (show supported R (Supports.compact X) F from s).property

def compactRow := ShortComplex.mk ((inclusion R (Supports.compact X)).app F)
  ((germ R).app F) (zero R F)

theorem row_exact (h : IsFlabby R F) : (compactRow R F).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((ShortComplex.ab_exact_iff _).mpr ?_)
    ((AddCommGrpCat.mono_iff_injective _).mpr (fun _ _ he ↦ Subtype.ext he)) (germ_epi R F h)
  intro s hs
  exact ⟨(⟨s,(germ_zero_iff R F s).mp hs⟩ : supported R (Supports.compact X) F),rfl⟩

end CompactSequence

end SheafModules

end ANNS.ChapterII
