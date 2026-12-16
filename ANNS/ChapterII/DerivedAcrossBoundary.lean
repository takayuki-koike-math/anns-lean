module

public import ANNS.ChapterII.DerivedAcrossComparison
public import ANNS.ChapterII.DerivedSquareHorseshoe

/-! # ANNS II.3.49, II.3.69. Commutation with connecting homomorphisms without any acyclicity assumption on images. -/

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

open Horseshoe
open DerivedSquare (rowImage horseshoeMap first_lift last_lift)
variable (S : Row C)

def diagram (S : Row C) : imageSequence F S ⟶ imageSequence G (rowImage A S) :=
  DerivedChange.image α S ≫ (G.mapHomologicalComplex _).mapShortComplex.map (horseshoeMap A S)

theorem left (q : ℕ) :
    (derived A α q).app S.val.X₁ ≫ (compareLeft G (rowImage A S) q).hom =
      (compareLeft F S q).hom ≫ homologyMap (diagram A α S).τ₁ q :=
  compare_link A α (Horseshoe.left S) (Horseshoe.left (rowImage A S)) (horseshoeMap A S).τ₁
    (first_lift A S) q

theorem right (q : ℕ) :
    (derived A α q).app S.val.X₃ ≫ (compareRight G (rowImage A S) q).hom =
      (compareRight F S q).hom ≫ homologyMap (diagram A α S).τ₃ q :=
  compare_link A α (Horseshoe.right S) (Horseshoe.right (rowImage A S)) (horseshoeMap A S).τ₃
    (last_lift A S) q

theorem boundary (n : ℕ) :
    Horseshoe.boundary F S n ≫ (derived A α (n+1)).app S.val.X₁ =
      (derived A α n).app S.val.X₃ ≫ Horseshoe.boundary G (rowImage A S) n := by
  let T := rowImage A S
  have he := HomologySequence.δ_naturality (diagram A α S) (image_shortExact S F)
    (image_shortExact T G) n (n+1) rfl
  rw [← cancel_mono (compareLeft G T (n+1)).hom,Category.assoc,left,
    ← Category.assoc,compare_boundary,Category.assoc,he,
    Category.assoc ((derived A α n).app _),compare_boundary,← Category.assoc ((derived A α n).app _),right,Category.assoc]

theorem derived_boundary {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ) :
    derivedBoundary F hS n ≫ (derived A α (n+1)).app S.X₁ =
      (derived A α n).app S.X₃ ≫ derivedBoundary G (hS.map_of_exact A) n :=
  boundary A α ⟨S,hS⟩ n

end ANNS.ChapterII.DerivedAcross
