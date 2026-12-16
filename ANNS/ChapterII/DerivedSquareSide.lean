module

public import ANNS.ChapterII.DerivedSquareAfter

/-! # ANNS II.3.49, II.3.74. After restricting coefficients on both sides of a left exact functor. -/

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

def side (q : ℕ) : (F.rightDerived q) ⋙ P ≅ A ⋙ G.rightDerived q :=
  (after F P q).symm ≪≫ derived A (𝟭 D) (G := G) e ha q

theorem side_zero (X : C) :
    (side A P e ha 0).hom.app X ≫ G.rightDerivedZeroIsoSelf.hom.app (A.obj X) =
      P.map (F.rightDerivedZeroIsoSelf.hom.app X) ≫ e.hom.app X := by
  have h := zero A (𝟭 D) (G := G) e ha X
  rw [← cancel_epi ((after F P 0).hom.app X),← Category.assoc,← Category.assoc,
    after_zero]
  simp only [side,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,Iso.hom_inv_id_app_assoc]
  exact h

theorem side_boundary (h : S.ShortExact) (q : ℕ) :
    P.map (derivedBoundary F h q) ≫ (side A P e ha (q+1)).hom.app S.X₁ =
      (side A P e ha q).hom.app S.X₃ ≫ derivedBoundary G (h.map_of_exact A) q := by
  have t := derived_boundary A (𝟭 D) (G := G) e ha h q
  rw [← cancel_epi ((after F P q).hom.app S.X₃),← Category.assoc,← after_boundary,
    Category.assoc,← Category.assoc ((after F P q).hom.app S.X₃)]
  simp only [side,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,Iso.hom_inv_id_app_assoc]
  exact t

end ANNS.ChapterII.DerivedSquare
