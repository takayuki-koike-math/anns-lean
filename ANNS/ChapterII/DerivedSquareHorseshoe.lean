module

public import ANNS.ChapterII.DerivedSquareLift
public import ANNS.ChapterII.DerivedSquareLink

/-! # ANNS II.3.49, II.3.74. Compatibility with the derived connecting morphism. -/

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

open Horseshoe
variable (S : Row C)

def diagram (S : Row C) : imageSequence F S ⟶ mapRow P (imageSequence G (rowImage A S)) :=
  DerivedChange.image α.hom S ≫
    ((G ⋙ P).mapHomologicalComplex _).mapShortComplex.map (horseshoeMap A S)

theorem left_eq (q : ℕ) :
    (derived A P α ha q).hom.app S.val.X₁ ≫ P.map (compareLeft G (rowImage A S) q).hom =
      (compareLeft F S q).hom ≫ homologyMap (diagram A P α S).τ₁ q ≫
        (classIso P (imageSequence G (rowImage A S)).X₁ q).hom :=
  compare_link A P α ha (left S) (left (rowImage A S)) (horseshoeMap A S).τ₁
    (first_lift A S) q

theorem right_eq (q : ℕ) :
    (derived A P α ha q).hom.app S.val.X₃ ≫ P.map (compareRight G (rowImage A S) q).hom =
      (compareRight F S q).hom ≫ homologyMap (diagram A P α S).τ₃ q ≫
        (classIso P (imageSequence G (rowImage A S)).X₃ q).hom :=
  compare_link A P α ha (right S) (right (rowImage A S)) (horseshoeMap A S).τ₃
    (last_lift A S) q

theorem boundary (n : ℕ) :
    Horseshoe.boundary F S n ≫ (derived A P α ha (n+1)).hom.app S.val.X₁ =
      (derived A P α ha n).hom.app S.val.X₃ ≫ P.map (Horseshoe.boundary G (rowImage A S) n) := by
  let T := rowImage A S
  have ht := image_shortExact T G
  have he := HomologySequence.δ_naturality (diagram A P α S) (image_shortExact S F)
    (map_short P ht) n (n+1) rfl
  rw [← cancel_mono (P.map (compareLeft G T (n+1)).hom),Category.assoc,left_eq,
    ← Category.assoc,compare_boundary,Category.assoc,← Category.assoc ((image_shortExact S F).δ _ _ _),
    he,Category.assoc,map_boundary,Category.assoc ((derived A P α ha n).hom.app _),
    ← P.map_comp,compare_boundary,P.map_comp,← Category.assoc ((derived A P α ha n).hom.app _),
    right_eq,Category.assoc,Category.assoc]

/-- Exact-square compatibility in all degrees, with the signs of II.3.47. -/
theorem derived_boundary {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    derivedBoundary F hS n ≫ (derived A P α ha (n+1)).hom.app S.X₁ =
      (derived A P α ha n).hom.app S.X₃ ≫ P.map (derivedBoundary G (hS.map_of_exact A) n) :=
  boundary A P α ha ⟨S,hS⟩ n

end ANNS.ChapterII.DerivedSquare
