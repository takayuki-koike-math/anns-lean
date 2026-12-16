module

public import ANNS.ChapterII.ResolutionRowComparison

/-! # ANNS II.3.47, II.3.49, II.3.80. Short exactness after sections from acyclicity of the kernel alone. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.ResolutionRow

universe u v w z

open HomologicalComplex ResolutionCycles ResolutionSign ShortComplex Horseshoe
attribute [local instance] DerivedSquare.proj1 DerivedSquare.proj2 DerivedSquare.proj3
variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type w} [Category.{z} D] [Abelian D]
    {S : ShortComplex C} {K : ShortComplex (CochainComplex C ℕ)}
variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]



theorem exact_of_first_zero (e : S.ShortExact) (z : IsZero ((F.rightDerived 1).obj S.X₁)) :
    (S.map F).ShortExact := by
  obtain ⟨hm,⟨_,ha⟩,hg,_⟩ := proposition_3_47_iii_zero F e
  exact ShortComplex.ShortExact.mk' ha hm (hg.epi z)

theorem map_rows (e : K.ShortExact) (r : ∀ n, definition_3_48 F (K.X₁.X n)) :
    (K.map (F.mapHomologicalComplex _)).ShortExact := by
  apply (shortExact_iff_degreewise_shortExact _).mpr
  intro n
  exact exact_of_first_zero F ((shortExact_iff_degreewise_shortExact _).mp e n) (r n 1 (by decide))

end ANNS.ChapterII.ResolutionRow
