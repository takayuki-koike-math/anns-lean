module

public import ANNS.ChapterII.LerayRowMaps

/-! # ANNS II.3.101–102. Naturality through degree two -/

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
    (k : T.ShortExact) (ka : definition_3_48 G T.X₂)
    (kb : definition_3_48 (G ⋙ H) T.X₂) (kc : definition_3_48 H (G.obj T.X₂)) (φ : S ⟶ T)

theorem first_natural :
    firstEdge G H h ha hb hc ≫ ((G ⋙ H).rightDerived 1).map φ.τ₁ =
      (H.rightDerived 1).map (G.map φ.τ₁) ≫ firstEdge G H k ka kb kc := by
  have := connectingZero_epi H (left_exact G h) hc
  have e : connectingZero H (left_exact G h) ≫ (H.rightDerived 1).map (G.map φ.τ₁) =
      H.map (mapB G h k φ) ≫ connectingZero H (left_exact G k) :=
    proposition_3_47_iii_zero_naturality H _ _ (leftMap G h k φ)
  rw [← cancel_epi (connectingZero H (left_exact G h)),← Category.assoc,firstEdge_eq,
    Category.assoc,proposition_3_47_iii_zero_naturality _ h k φ,
    ← Category.assoc (connectingZero H _),e,Category.assoc,firstEdge_eq,
    ← Category.assoc,← Category.assoc,Functor.comp_map,← H.map_comp,← H.map_comp,mapB_ι]

theorem obstruction_natural :
    obstruction G H h ha hb hc ≫ H.map ((G.rightDerived 1).map φ.τ₁) =
      ((G ⋙ H).rightDerived 1).map φ.τ₁ ≫ obstruction G H k ka kb kc := by
  have := connectingZero_epi (G ⋙ H) h hb
  rw [← cancel_epi (connectingZero (G ⋙ H) h),← Category.assoc,obstruction_eq,
    ← Category.assoc,proposition_3_47_iii_zero_naturality _ h k φ,Category.assoc,
    obstruction_eq,Functor.comp_map,← H.map_comp,← H.map_comp,proposition_3_47_iii_zero_naturality G h k φ]

omit [PreservesFiniteLimits H] in
theorem shift_natural :
    (shift G H h hc).hom ≫ (H.rightDerived 2).map (G.map φ.τ₁) =
      (H.rightDerived 1).map (mapB G h k φ) ≫ (shift G H k kc).hom :=
  proposition_3_47_iii_naturality H (left_exact G h) (left_exact G k) (leftMap G h k φ) 1

omit [PreservesFiniteLimits H] in
theorem transgression_natural :
    transgression G H h ha hc ≫ (H.rightDerived 2).map (G.map φ.τ₁) =
      H.map ((G.rightDerived 1).map φ.τ₁) ≫ transgression G H k ka kc := by
  have e : connectingZero H (right_exact G h ha) ≫ (H.rightDerived 1).map (mapB G h k φ) =
      H.map ((G.rightDerived 1).map φ.τ₁) ≫ connectingZero H (right_exact G k ka) :=
    proposition_3_47_iii_zero_naturality H _ _ (rightMap G h k φ)
  unfold transgression
  rw [Category.assoc,shift_natural G H h hc k kc φ,← Category.assoc,e,Category.assoc]

end LerayFive

end ANNS.ChapterII
