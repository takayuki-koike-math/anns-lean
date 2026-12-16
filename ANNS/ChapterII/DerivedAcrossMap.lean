module

public import ANNS.ChapterII.DerivedAcrossUnique
public import ANNS.ChapterII.DerivedAcrossCanonical

/-! # ANNS II.3.49, II.3.69. Base change with a morphism of coefficients on the target. -/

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

def map (v : A.obj X ⟶ Z) (q : ℕ) :
    (F.rightDerived q).obj X ⟶ (G.rightDerived q).obj Z :=
  (derived A α q).app X ≫ (G.rightDerived q).map v

theorem map_natural (v : A.obj X ⟶ Z) (w : A.obj Y ⟶ W)
    (i : X ⟶ Y) (j : Z ⟶ W) (e : v ≫ j = A.map i ≫ w) (q : ℕ) :
    (F.rightDerived q).map i ≫ map A α w q = map A α v q ≫ (G.rightDerived q).map j := by
  rw [map,map,Category.assoc,← CategoryTheory.Functor.map_comp,e,
    CategoryTheory.Functor.map_comp,← Category.assoc,(derived A α q).naturality,Category.assoc]
  rfl

theorem map_base (v : A.obj X ⟶ Z) :
    F.toRightDerivedZero.app X ≫ map A α v 0 =
      α.app X ≫ G.map v ≫ G.toRightDerivedZero.app Z := by
  rw [map,← Category.assoc,derived_zero,Category.assoc,← G.toRightDerivedZero.naturality]

theorem map_zero (v : A.obj X ⟶ Z) :
    map A α v 0 ≫ G.rightDerivedZeroIsoSelf.hom.app Z =
      F.rightDerivedZeroIsoSelf.hom.app X ≫ α.app X ≫ G.map v := by
  rw [map,Category.assoc,G.rightDerivedZeroIsoSelf.hom.naturality,
    ← Category.assoc,zero,Category.assoc]

theorem map_boundary {S : ShortComplex C} {R : ShortComplex B}
    (hs : S.ShortExact) (hr : R.ShortExact) (φ : S.map A ⟶ R) (q : ℕ) :
    derivedBoundary F hs q ≫ map A α φ.τ₁ (q+1) =
      map A α φ.τ₃ q ≫ derivedBoundary G hr q := by
  rw [map,map,← Category.assoc,derived_boundary,Category.assoc,Category.assoc]
  exact congrArg ((derived A α q).app S.X₃ ≫ ·)
    (proposition_3_47_iii_naturality G (hs.map_of_exact A) hr φ q)

variable {F' : C ⥤ D} [F'.Additive] [PreservesFiniteLimits F']
    {G' : B ⥤ D} [G'.Additive] [PreservesFiniteLimits G']
    (β : F' ⟶ A ⋙ G') (u : F ⟶ F') (v : G ⟶ G')

theorem map_change (e : ∀ X, u.app X ≫ β.app X = α.app X ≫ v.app (A.obj X))
    (i : A.obj X ⟶ Z) (q : ℕ) :
    (NatTrans.rightDerived u q).app X ≫ map A β i q =
      map A α i q ≫ (NatTrans.rightDerived v q).app Z := by
  rw [map,map,← Category.assoc,natural A α β u v e,
    Category.assoc,Category.assoc,(NatTrans.rightDerived v q).naturality]

end ANNS.ChapterII.DerivedAcross
