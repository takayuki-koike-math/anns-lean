module

public import ANNS.ChapterII.DerivedAcrossBoundary
public import ANNS.ChapterII.DerivedAcrossZero
public import ANNS.ChapterII.DerivedSquareUnique

/-! # ANNS II.3.49, II.3.69. Uniqueness and functoriality in both section functors. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedAcross

universe c b d hc hb hd

open HomologicalComplex ResolutionCycles ResolutionSign
variable {C : Type c} [Category.{hc} C] [Abelian C]
    {B : Type b} [Category.{hb} B] [Abelian B]
    {D : Type d} [Category.{hd} D] [Abelian D]

variable (A : C ⥤ B) [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
    {F : C ⥤ D} [F.Additive] {G : B ⥤ D} [G.Additive]
    (α : F ⟶ A ⋙ G) {X Y : C} {Z W : B}
    {K L : CochainComplex C ℕ} {T U : CochainComplex B ℕ}
    {a : X ⟶ K.X 0} {b : Y ⟶ L.X 0} {c : Z ⟶ T.X 0}

variable [EnoughInjectives C] [EnoughInjectives B]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution G T c)

theorem unique (m : ∀ (X : C) (q : ℕ),
    (F.rightDerived q).obj X ⟶ (G.rightDerived q).obj (A.obj X))
    (m₀ : ∀ X, m X 0 ≫ G.rightDerivedZeroIsoSelf.hom.app (A.obj X) =
      F.rightDerivedZeroIsoSelf.hom.app X ≫ α.app X)
    (mδ : ∀ {S : ShortComplex C} (h : S.ShortExact) [Injective S.X₂] (q : ℕ),
      derivedBoundary F h q ≫ m S.X₁ (q+1) =
        m S.X₃ q ≫ derivedBoundary G (h.map_of_exact A) q)
    (X : C) (q : ℕ) : m X q = (derived A α q).app X := by
  induction q generalizing X with
  | zero => rw [← cancel_mono (G.rightDerivedZeroIsoSelf.hom.app (A.obj X)),m₀,zero]
  | succ q ih =>
    have hi : Injective (LerayFive.presentation X).X₂ := inferInstanceAs (Injective (Injective.under X))
    have := DerivedSquare.boundary_epi (F := F) (LerayFive.short X) q
    exact (cancel_epi (derivedBoundary F (LerayFive.short X) q)).mp
      ((mδ (LerayFive.short X) q).trans (by
        rw [ih]
        exact (derived_boundary A α (LerayFive.short X) q).symm))

variable {F' : C ⥤ D} [F'.Additive] [PreservesFiniteLimits F']
    {G' : B ⥤ D} [G'.Additive] [PreservesFiniteLimits G']
    (β : F' ⟶ A ⋙ G') (u : F ⟶ F') (v : G ⟶ G')

theorem natural (e : ∀ X, u.app X ≫ β.app X = α.app X ≫ v.app (A.obj X))
    (X : C) (q : ℕ) :
    (NatTrans.rightDerived u q).app X ≫ (derived A β q).app X =
      (derived A α q).app X ≫ (NatTrans.rightDerived v q).app (A.obj X) := by
  induction q generalizing X with
  | zero =>
    rw [← cancel_mono (G'.rightDerivedZeroIsoSelf.hom.app (A.obj X)),Category.assoc,
      zero,← Category.assoc,DerivedChange.rightDerived_zero,
      Category.assoc,e,Category.assoc,DerivedChange.rightDerived_zero,
      ← Category.assoc ((derived A α 0).app X),zero,Category.assoc]
  | succ q ih =>
    let T := LerayFive.presentation X
    have hi : Injective T.X₂ := inferInstanceAs (Injective (Injective.under X))
    have := DerivedSquare.boundary_epi (F := F) (LerayFive.short X) q
    have hs : T.ShortExact := LerayFive.short X
    change _ = (derived A α (q+1)).app T.X₁ ≫
      (NatTrans.rightDerived v (q+1)).app (A.obj T.X₁)
    rw [← cancel_epi (derivedBoundary F hs q),← Category.assoc,
      DerivedChange.derived,Category.assoc,derived_boundary,← Category.assoc,ih,
      ← Category.assoc (derivedBoundary F hs q),derived_boundary,Category.assoc,Category.assoc]
    exact congrArg ((derived A α q).app T.X₃ ≫ ·)
      (DerivedChange.derived v (T.map A) (hs.map_of_exact A) q).symm

end ANNS.ChapterII.DerivedAcross
