module

public import ANNS.ChapterII.LerayTransgression

/-! # ANNS II.3.101–102. The low-degree sequence from two successive acyclic embeddings -/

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

variable {N : ModuleCat.{r} R} (m : (H.rightDerived 1).obj (G.obj S.X₃) ⟶ N)

def outgoing (hc : definition_3_48 H (G.obj S.X₂))
    (m : (H.rightDerived 1).obj (G.obj S.X₃) ⟶ N) :=
  (shift G H h hc).inv ≫ (H.rightDerived 1).map (inclusion G h) ≫ m

theorem third_exact [Mono m] :
    ExactPair (transgression G H h ha hc) (outgoing G H h hc m) := by
  have e := (proposition_3_47_iii_zero H (right_exact G h ha)).2.2.2
  have k := post_mono _ _ m e
  exact k.transport (Iso.refl _) (shift G H h hc).symm (Iso.refl _)
    (by simp [transgression]) (by simp [outgoing])

structure FiveTerm {A B₀ L M K : ModuleCat.{r} R}
    (a : A ⟶ B₀) (b : B₀ ⟶ L) (c : L ⟶ M) (d : M ⟶ K) : Prop where
  initial : Mono a
  atSecond : ExactPair a b
  atThird : ExactPair b c
  atFourth : ExactPair c d

theorem remark_3_102 [Mono m] :
    FiveTerm (firstEdge G H h ha hb hc) (obstruction G H h ha hb hc)
      (transgression G H h ha hc) (outgoing G H h hc m) :=
  ⟨firstEdge_mono G H h ha hb hc, first_exact G H h ha hb hc,
    second_exact G H h ha hb hc, third_exact G H h ha hc m⟩

end LerayFive

end ANNS.ChapterII
