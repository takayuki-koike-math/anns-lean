module

public import ANNS.ChapterII.LerayNaturality

/-! # ANNS II.3.101–102. Naturality of all four arrows in the coefficient object -/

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

variable (p : AcyclicImages G H) {A A' : C} (f : A ⟶ A')

theorem edge₁_natural :
    edge₁ G H p A ≫ ((G ⋙ H).rightDerived 1).map f =
      (H.rightDerived 1).map (G.map f) ≫ edge₁ G H p A' := by
  obtain ⟨φ,rfl⟩ := extend_map f
  exact first_natural G H (short A) _ _ _ (short A') _ _ _ φ

theorem epsilon_natural :
    epsilon G H p A ≫ H.map ((G.rightDerived 1).map f) =
      ((G ⋙ H).rightDerived 1).map f ≫ epsilon G H p A' := by
  obtain ⟨φ,rfl⟩ := extend_map f
  exact obstruction_natural G H (short A) _ _ _ (short A') _ _ _ φ

omit [PreservesFiniteLimits H] in
theorem tau_natural :
    tau G H p A ≫ (H.rightDerived 2).map (G.map f) =
      H.map ((G.rightDerived 1).map f) ≫ tau G H p A' := by
  obtain ⟨φ,rfl⟩ := extend_map f
  exact transgression_natural G H (short A) _ _ (short A') _ _ φ

theorem edge₂_natural :
    edge₂ G H p A ≫ ((G ⋙ H).rightDerived 2).map f =
      (H.rightDerived 2).map (G.map f) ≫ edge₂ G H p A' := by
  obtain ⟨φ,rfl⟩ := extend_map f
  have e := shift_natural G H (short A) (p (Injective.under A))
    (short A') (p (Injective.under A')) φ
  have w : (secondShift G H A).hom ≫ ((G ⋙ H).rightDerived 2).map φ.τ₁ =
      ((G ⋙ H).rightDerived 1).map φ.τ₃ ≫ (secondShift G H A').hom :=
    proposition_3_47_iii_naturality (G ⋙ H) (short A) (short A') φ 1
  unfold edge₂ outgoing
  simp only [Category.assoc, w]
  rw [← cancel_epi (shift G H (short A) (p (Injective.under A))).hom,
    ← Category.assoc,Iso.hom_inv_id,Category.id_comp,
    ← Category.assoc _ ((H.rightDerived 2).map _),e,Category.assoc,
    Iso.hom_inv_id_assoc,← Category.assoc ((H.rightDerived 1).map (mapB G _ _ φ)),
    ← Functor.map_comp,mapB_ι,Functor.map_comp,
    Category.assoc,← Category.assoc (edge₁ _ _ _ _),edge₁_natural,Category.assoc]

end LerayFive

end ANNS.ChapterII
