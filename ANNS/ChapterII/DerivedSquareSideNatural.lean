module

public import ANNS.ChapterII.DerivedSquareSide
public import ANNS.ChapterII.DerivedChangeResolution

/-! # ANNS II.3.49, II.3.74. The derived comparison is compatible with transformations on both sides. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedSquare

universe c b d e hc hb hd he

open HomologicalComplex ResolutionCycles ResolutionSign
variable {C : Type c} [Category.{hc} C] [Abelian C]
    {B : Type b} [Category.{hb} B] [Abelian B]
    {D : Type d} [Category.{hd} D] [Abelian D]
    {E : Type e} [Category.{he} E] [Abelian E]

variable [EnoughInjectives C] [EnoughInjectives B]
    (A : C ⥤ B) [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
    (P : E ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {F : C ⥤ E} [F.Additive] [PreservesFiniteLimits F]
    {G : B ⥤ D} [G.Additive] [PreservesFiniteLimits G]
    (e : F ⋙ P ≅ A ⋙ G) (ha : ∀ I : C, Injective I → definition_3_48 G (A.obj I))
    {X : C} {S : ShortComplex C}

variable {F' : C ⥤ E} [F'.Additive] [PreservesFiniteLimits F']
    {G' : B ⥤ D} [G'.Additive] [PreservesFiniteLimits G']
    (e' : F' ⋙ P ≅ A ⋙ G') (ha' : ∀ I : C, Injective I → definition_3_48 G' (A.obj I))
    (u : F ⟶ F') (v : G ⟶ G')

theorem side_natural (h : ∀ X, P.map (u.app X) ≫ e'.hom.app X = e.hom.app X ≫ v.app (A.obj X))
    (X : C) (q : ℕ) :
    P.map ((NatTrans.rightDerived u q).app X) ≫ (side A P e' ha' q).hom.app X =
      (side A P e ha q).hom.app X ≫ (NatTrans.rightDerived v q).app (A.obj X) := by
  induction q generalizing X with
  | zero =>
    rw [← cancel_mono (G'.rightDerivedZeroIsoSelf.hom.app (A.obj X)),Category.assoc,
      side_zero,← Category.assoc,← P.map_comp,DerivedChange.rightDerived_zero,
      P.map_comp,Category.assoc,h,Category.assoc,DerivedChange.rightDerived_zero,
      ← Category.assoc ((side A P e ha 0).hom.app X),side_zero,Category.assoc]
  | succ q ih =>
    let T := LerayFive.presentation X
    have hi : Injective T.X₂ := inferInstanceAs (Injective (Injective.under X))
    have he := boundary_epi (F := F) (LerayFive.short X) q
    have hs : T.ShortExact := LerayFive.short X
    change _ = (side A P e ha (q+1)).hom.app T.X₁ ≫
      (NatTrans.rightDerived v (q+1)).app (A.obj T.X₁)
    rw [← cancel_epi (P.map (derivedBoundary F hs q)),← Category.assoc,← P.map_comp,
      DerivedChange.derived,P.map_comp,Category.assoc,side_boundary,← Category.assoc,ih,
      ← Category.assoc (P.map _),side_boundary,Category.assoc,Category.assoc]
    exact congrArg ((side A P e ha q).hom.app T.X₃ ≫ ·)
      (DerivedChange.derived v (T.map A) (hs.map_of_exact A) q).symm

end ANNS.ChapterII.DerivedSquare
