module

public import ANNS.ChapterII.DerivedAcrossRealization

/-! # ANNS II.3.49, II.3.74. The realized comparison agrees with change of coefficients. -/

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


theorem project_realize (h : IsAcyclicResolution F K a)
    (k : IsAcyclicResolution G (applied A K) (A.map a)) (q : ℕ) :
    (side A (P ⋙ Q) e ha q).hom.app X ≫ (DerivedAcross.realize k Q (reindex A P Q e K) q).hom =
      Q.map (projected P h q).hom := by
  simp only [DerivedAcross.realize,Iso.trans_hom,homologyMapIso_hom,Iso.symm_hom]
  rw [← Category.assoc,project A P Q e ha h k]
  simp only [Category.assoc]
  rw [← Category.assoc (homologyMap (reindex A P Q e K).hom q),← homologyMap_comp,
    Iso.hom_inv_id,homologyMap_id,Category.id_comp,Iso.inv_hom_id,Category.comp_id]

end ANNS.ChapterII.DerivedSquare
