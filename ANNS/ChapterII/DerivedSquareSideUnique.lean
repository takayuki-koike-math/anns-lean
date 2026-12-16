module

public import ANNS.ChapterII.DerivedSquareSide

/-! # ANNS II.3.49, II.3.74. Uniqueness and reflection of acyclicity under an exact faithful output functor. -/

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

theorem side_unique
    (m : ∀ (X : C) q, P.obj ((F.rightDerived q).obj X) ⟶ (G.rightDerived q).obj (A.obj X))
    (m₀ : ∀ X, m X 0 ≫ G.rightDerivedZeroIsoSelf.hom.app (A.obj X) =
      P.map (F.rightDerivedZeroIsoSelf.hom.app X) ≫ e.hom.app X)
    (mδ : ∀ {T : ShortComplex C} (h : T.ShortExact) [Injective T.X₂] (q : ℕ),
      P.map (derivedBoundary F h q) ≫ m T.X₁ (q+1) =
        m T.X₃ q ≫ derivedBoundary G (h.map_of_exact A) q)
    (X : C) (q : ℕ) : m X q = (side A P e ha q).hom.app X := by
  induction q generalizing X with
  | zero =>
    rw [← cancel_mono (G.rightDerivedZeroIsoSelf.hom.app (A.obj X)),m₀,side_zero]
  | succ q ih =>
    have hi : Injective (LerayFive.presentation X).X₂ := inferInstanceAs (Injective (Injective.under X))
    have he := boundary_epi (F := F) (LerayFive.short X) q
    apply (cancel_epi (P.map (derivedBoundary F (LerayFive.short X) q))).mp
    exact (mδ (LerayFive.short X) q).trans (by
      rw [ih]
      exact (side_boundary A P e ha (LerayFive.short X) q).symm)

include e ha in
theorem side_acyclic_iff [P.Faithful] (X : C) :
    definition_3_48 G (A.obj X) ↔ definition_3_48 F X := by
  rw [← acyclic_iff F P]
  constructor
  · intro h q hq
    exact (h q hq).of_iso ((after F P q).app X ≪≫ (side A P e ha q).app X)
  · intro h q hq
    exact (h q hq).of_iso ((after F P q).app X ≪≫ (side A P e ha q).app X).symm

end ANNS.ChapterII.DerivedSquare
