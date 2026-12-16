module

public import ANNS.ChapterII.LerayEdgeNaturality
public import ANNS.ChapterII.AcyclicResolution

/-! # ANNS II.3.102. Computation of the four Leray maps using acyclic terms -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z r

namespace LerayFive

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    {D : Type w} [Category.{z} D] [Abelian D] [EnoughInjectives D]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    {R : Type r} [Ring R] (H : D ⥤ ModuleCat.{r} R) [H.Additive] [PreservesFiniteLimits H]
    {S : ShortComplex C} (h : S.ShortExact)
    (ha : definition_3_48 G S.X₂) (hb : definition_3_48 (G ⋙ H) S.X₂)
    (hc : definition_3_48 H (G.obj S.X₂))
    (p : AcyclicImages G H)

include h in
theorem compare_presentation : ∃ φ : S ⟶ presentation S.X₁, φ.τ₁ = 𝟙 S.X₁ := by
  have := h.mono_f
  have := h.epi_g
  let i := Injective.factorThru (Injective.ι S.X₁) S.f
  have hi : S.f ≫ i = Injective.ι S.X₁ := Injective.comp_factorThru _ _
  have he : S.f ≫ i ≫ (presentation S.X₁).g = 0 := by
    rw [← Category.assoc,hi,cokernel.condition]
  exact ⟨ShortComplex.homMk (𝟙 _) i (h.exact.desc _ he)
    (by rw [Category.id_comp,hi]) (h.exact.g_desc _ he).symm,rfl⟩

theorem acyclic_first :
    firstEdge G H h ha hb hc = edge₁ G H p S.X₁ := by
  obtain ⟨φ,hφ⟩ := compare_presentation h
  have w := first_natural G H h ha hb hc (short S.X₁)
    (definition_3_48_injective G (Injective.under S.X₁))
    (definition_3_48_injective (G ⋙ H) (Injective.under S.X₁)) (p (Injective.under S.X₁)) φ
  rw [hφ,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp] at w
  exact w

theorem acyclic_obstruction :
    obstruction G H h ha hb hc = epsilon G H p S.X₁ := by
  obtain ⟨φ,hφ⟩ := compare_presentation h
  have w := obstruction_natural G H h ha hb hc (short S.X₁)
    (definition_3_48_injective G (Injective.under S.X₁))
    (definition_3_48_injective (G ⋙ H) (Injective.under S.X₁)) (p (Injective.under S.X₁)) φ
  rw [hφ,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp] at w
  exact w

omit [PreservesFiniteLimits H] in
theorem acyclic_transgression :
    transgression G H h ha hc = tau G H p S.X₁ := by
  obtain ⟨φ,hφ⟩ := compare_presentation h
  have w := transgression_natural G H h ha hc (short S.X₁)
    (definition_3_48_injective G (Injective.under S.X₁)) (p (Injective.under S.X₁)) φ
  rw [hφ,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,
    Category.comp_id,Category.id_comp] at w
  exact w

theorem acyclic_outgoing :
    outgoing G H h hc (edge₁ G H p S.X₃ ≫
      (dimensionShift (G ⋙ H) h hb 1 (Nat.zero_lt_succ _)).hom) = edge₂ G H p S.X₁ := by
  obtain ⟨φ,hφ⟩ := compare_presentation h
  have e := shift_natural G H h hc (short S.X₁) (p (Injective.under S.X₁)) φ
  have w : (dimensionShift (G ⋙ H) h hb 1 (Nat.zero_lt_succ _)).hom ≫
        ((G ⋙ H).rightDerived 2).map φ.τ₁ =
      ((G ⋙ H).rightDerived 1).map φ.τ₃ ≫ (secondShift G H S.X₁).hom :=
    proposition_3_47_iii_naturality (G ⋙ H) h (short S.X₁) φ 1
  rw [hφ,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.comp_id] at e
  rw [hφ,CategoryTheory.Functor.map_id,Category.comp_id] at w
  unfold edge₂ outgoing
  rw [← cancel_epi (shift G H h hc).hom,Iso.hom_inv_id_assoc,
    w,← Category.assoc (edge₁ _ _ _ _),edge₁_natural,Category.assoc,
    e,Category.assoc,Iso.hom_inv_id_assoc,
    ← Category.assoc ((H.rightDerived 1).map (mapB G _ _ φ)),← CategoryTheory.Functor.map_comp,mapB_ι,
    CategoryTheory.Functor.map_comp,Category.assoc]

end LerayFive

end ANNS.ChapterII
