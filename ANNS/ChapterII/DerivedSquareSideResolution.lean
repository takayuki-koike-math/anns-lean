module

public import ANNS.ChapterII.DerivedSquareSide

/-! # ANNS II.3.49, II.3.74. Compute the change of coefficients on an arbitrary common acyclic resolution. -/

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

theorem class_id (K : CochainComplex D ℕ) (q : ℕ) :
    (classIso (𝟭 D) K q).hom = 𝟙 (K.homology q) := by
  have c : (cycleIso (𝟭 D) K q).hom = 𝟙 (K.cycles q) := by
    erw [← cancel_mono (K.iCycles q),Category.id_comp]
    exact cycles_i (𝟭 D) K q
  erw [← cancel_epi (K.homologyπ q),Category.comp_id]
  have t := cycles_π (𝟭 D) K q
  erw [c,Category.id_comp] at t
  exact t

theorem side_canonical {K : CochainComplex C ℕ} {a : X ⟶ K.X 0}
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution G (applied A K) (A.map a)) (q : ℕ) :
    (side A P e ha q).hom.app X ≫ (canonical G k q).hom =
    P.map (canonical F h q).hom ≫ (classIso P (applied F K) q).inv ≫
      homologyMap ((NatIso.mapHomologicalComplex e _).app K).hom q := by
  have hd := derived_eq A (𝟭 D) (G := G) e (after_resolution F P h) k ha q
  have hm := comparison_eq A (𝟭 D) (G := G) e (after_resolution F P h) k q
  rw [← hd,transport,Iso.trans_hom,homologyMapIso_hom,class_id] at hm
  erw [Category.comp_id] at hm
  rw [← cancel_epi ((after F P q).hom.app X),← Category.assoc,
    ← Category.assoc ((after F P q).hom.app X),after_canonical,Category.assoc,Category.assoc]
  erw [Iso.hom_inv_id_assoc]
  simp only [side,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,Category.assoc,Iso.hom_inv_id_app_assoc]
  exact hm

end ANNS.ChapterII.DerivedSquare
