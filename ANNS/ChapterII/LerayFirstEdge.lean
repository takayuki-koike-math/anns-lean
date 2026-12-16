module

public import ANNS.ChapterII.LeraySplice

/-! # ANNS II.3.101–102. First edge and obstruction map -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z r

namespace LerayFive

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D] [EnoughInjectives D]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    {R : Type r} [Ring R] (H : D ⥤ ModuleCat.{r} R) [H.Additive] [PreservesFiniteLimits H]
    {S T : ShortComplex C} (h : S.ShortExact)
    (ha : definition_3_48 G S.X₂) (hb : definition_3_48 (G ⋙ H) S.X₂)
    (hc : definition_3_48 H (G.obj S.X₂))

include ha hb hc in
theorem first_terms :
    ∃ (u : (H.rightDerived 1).obj (G.obj S.X₁) ⟶ ((G ⋙ H).rightDerived 1).obj S.X₁)
      (v : ((G ⋙ H).rightDerived 1).obj S.X₁ ⟶ H.obj ((G.rightDerived 1).obj S.X₁)),
      connectingZero H (left_exact G h) ≫ u =
        H.map (inclusion G h) ≫ connectingZero (G ⋙ H) h ∧
      connectingZero (G ⋙ H) h ≫ v = H.map (connectingZero G h) ∧
      Mono u ∧ ExactPair u v := by
  have hp := (proposition_3_47_iii_zero H (left_exact G h)).2.2.1
  have hq := (proposition_3_47_iii_zero (G ⋙ H) h).2.2.1
  have hr := (proposition_3_47_iii_zero H (right_exact G h ha)).2.1
  have : Mono (H.map (inclusion G h)) := H.map_mono _
  have := connectingZero_epi H (left_exact G h) hc
  have := connectingZero_epi (G ⋙ H) h hb
  rw [Functor.comp_map,← factor_eq G h,H.map_comp] at hq
  exact splice hp hq hr

end LerayFive

end ANNS.ChapterII
