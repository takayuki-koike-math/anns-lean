module

public import ANNS.ChapterII.DerivedSquareSideResolution
public import ANNS.ChapterII.DerivedSquareCompose

/-! # ANNS II.3.49, II.3.74. Identify the canonical comparison through two exact forgetful functors. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedSquare

universe c b d e t hc hb hd he ht

open HomologicalComplex ResolutionCycles ResolutionSign
variable {C : Type c} [Category.{hc} C] [Abelian C]
    {B : Type b} [Category.{hb} B] [Abelian B]
    {D : Type d} [Category.{hd} D] [Abelian D]
    {E : Type e} [Category.{he} E] [Abelian E]
    {T : Type t} [Category.{ht} T] [Abelian T]

variable [EnoughInjectives C] [EnoughInjectives B]
    (A : C ⥤ B) [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
    (P : E ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (Q : D ⥤ T) [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    {F : C ⥤ E} [F.Additive] [PreservesFiniteLimits F]
    {G : B ⥤ T} [G.Additive] [PreservesFiniteLimits G]
    (e : F ⋙ P ⋙ Q ≅ A ⋙ G) (ha : ∀ I : C, Injective I → definition_3_48 G (A.obj I))
    {X : C} {K : CochainComplex C ℕ} {a : X ⟶ K.X 0}

def projected (h : IsAcyclicResolution F K a) (q : ℕ) :
    P.obj ((F.rightDerived q).obj X) ≅ (applied P (applied F K)).homology q :=
  P.mapIso (canonical F h q) ≪≫ (classIso P (applied F K) q).symm

def reindex (K : CochainComplex C ℕ) :
    applied Q (applied P (applied F K)) ≅ applied G (applied A K) :=
  (NatIso.mapHomologicalComplex e _).app K

theorem project (h : IsAcyclicResolution F K a)
    (k : IsAcyclicResolution G (applied A K) (A.map a)) (q : ℕ) :
    (side A (P ⋙ Q) e ha q).hom.app X ≫ (canonical G k q).hom =
      Q.map (projected P h q).hom ≫
        (classIso Q (applied P (applied F K)) q).inv ≫
          homologyMap (reindex A P Q e K).hom q := by
  rw [side_canonical,class_comp_inv,projected,Iso.trans_hom,Q.map_comp,
    Category.assoc,Category.assoc]
  rfl

end ANNS.ChapterII.DerivedSquare
