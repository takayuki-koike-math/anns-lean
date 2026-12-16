module

public import ANNS.ChapterII.DerivedSquareZero
public import ANNS.ChapterII.DerivedSquareHorseshoe
public import ANNS.ChapterII.LerayComposite

/-! # ANNS II.3.49, II.3.74. The derived square is characterized by degree zero and boundaries. -/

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
variable (A : C ⥤ B) [A.Additive]
    (P : E ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {F : C ⥤ D} [F.Additive] {G : B ⥤ E} [G.Additive]
    (α : F ≅ A ⋙ G ⋙ P) {K L : CochainComplex C ℕ}

variable [EnoughInjectives C] [EnoughInjectives B]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    {X Y : C} {a : X ⟶ K.X 0} {b : Y ⟶ L.X 0}
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution F L b)
    (h' : IsAcyclicResolution G (applied A K) (A.map a))
    (k' : IsAcyclicResolution G (applied A L) (A.map b))

variable [PreservesFiniteLimits A] [PreservesFiniteColimits A]
    (ha : ∀ I : C, Injective I → definition_3_48 G (A.obj I))

omit [PreservesFiniteLimits F] in
theorem boundary_epi {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂] (q : ℕ) :
    Epi (derivedBoundary F hS q) :=
  (proposition_3_47_iii F hS q).2.2.epi (definition_3_48_injective F _ (q+1) (Nat.succ_pos q))

include ha in
/-- The extension is forced, even if a competing family is not assumed natural. -/
theorem unique (m : ∀ (X : C) (q : ℕ), (F.rightDerived q).obj X ⟶
    P.obj ((G.rightDerived q).obj (A.obj X)))
    (m₀ : ∀ X, m X 0 ≫ P.map (G.rightDerivedZeroIsoSelf.hom.app (A.obj X)) =
      F.rightDerivedZeroIsoSelf.hom.app X ≫ α.hom.app X)
    (mδ : ∀ {S : ShortComplex C} (h : S.ShortExact) [Injective S.X₂] (q : ℕ),
      derivedBoundary F h q ≫ m S.X₁ (q+1) =
        m S.X₃ q ≫ P.map (derivedBoundary G (h.map_of_exact A) q))
    (X : C) (q : ℕ) : m X q = (derived A P α ha q).hom.app X := by
  induction q generalizing X with
  | zero =>
    rw [← cancel_mono (P.map (G.rightDerivedZeroIsoSelf.hom.app (A.obj X))),m₀,zero]
  | succ q ih =>
    have hi : Injective (LerayFive.presentation X).X₂ := inferInstanceAs (Injective (Injective.under X))
    have he := boundary_epi (F := F) (LerayFive.short X) q
    exact (cancel_epi (derivedBoundary F (LerayFive.short X) q)).mp
      ((mδ (LerayFive.short X) q).trans (by
        rw [ih]
        exact (derived_boundary A P α ha (LerayFive.short X) q).symm))

end ANNS.ChapterII.DerivedSquare
