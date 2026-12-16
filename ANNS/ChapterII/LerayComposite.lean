module

public import ANNS.ChapterII.LerayFiveTerms

/-! # ANNS II.3.101–102. The five-term sequence for a composite of left exact functors -/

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

abbrev presentation (A : C) : ShortComplex C :=
  ShortComplex.mk (Injective.ι A) (cokernel.π (Injective.ι A)) (cokernel.condition _)

theorem short (A : C) : (presentation A).ShortExact := by
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ ?_) ?_ ?_
  · exact cokernelIsCokernel (Injective.ι A)
  · exact inferInstanceAs (Mono (Injective.ι A))
  · exact inferInstanceAs (Epi (cokernel.π (Injective.ι A)))

/-- The hypothesis needed for the composite-functor construction. -/
def AcyclicImages (G : C ⥤ D) (H : D ⥤ ModuleCat.{r} R) [H.Additive] : Prop :=
  ∀ (A : C) [Injective A], definition_3_48 H (G.obj A)

variable (p : AcyclicImages G H) (A : C)

abbrev edge₁ :=
  firstEdge G H (short A) (definition_3_48_injective G (Injective.under A))
    (definition_3_48_injective (G ⋙ H) (Injective.under A)) (p (Injective.under A))

abbrev epsilon :=
  obstruction G H (short A) (definition_3_48_injective G (Injective.under A))
    (definition_3_48_injective (G ⋙ H) (Injective.under A)) (p (Injective.under A))

abbrev tau :=
  transgression G H (short A) (definition_3_48_injective G (Injective.under A)) (p (Injective.under A))

theorem edge₁_mono : Mono (edge₁ G H p A) :=
  firstEdge_mono _ _ _ _ _ _

def secondShift :=
  dimensionShift (G ⋙ H) (short A) (definition_3_48_injective (G ⋙ H) (Injective.under A))
    1 (Nat.zero_lt_succ _)

def edge₂ : (H.rightDerived 2).obj (G.obj A) ⟶ ((G ⋙ H).rightDerived 2).obj A :=
  outgoing G H (short A) (p (Injective.under A))
    (edge₁ G H p (presentation A).X₃ ≫ (secondShift G H A).hom)

theorem composite_five_term :
    FiveTerm (edge₁ G H p A) (epsilon G H p A) (tau G H p A) (edge₂ G H p A) := by
  have := edge₁_mono G H p (presentation A).X₃
  exact remark_3_102 G H (short A) (definition_3_48_injective G (Injective.under A))
    (definition_3_48_injective (G ⋙ H) (Injective.under A)) (p (Injective.under A))
    (edge₁ G H p (presentation A).X₃ ≫ (secondShift G H A).hom)

end LerayFive

end ANNS.ChapterII
