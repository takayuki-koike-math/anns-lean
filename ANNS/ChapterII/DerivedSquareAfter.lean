module

public import ANNS.ChapterII.DerivedSquareUnique

/-! # ANNS II.3.49, II.3.74. Right derived functors commute with postcomposition by an exact functor. -/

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

variable [EnoughInjectives C] (F : C ⥤ E) [F.Additive] [PreservesFiniteLimits F]
    (P : E ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {X : C}

def after (q : ℕ) : (F ⋙ P).rightDerived q ≅ F.rightDerived q ⋙ P :=
  derived (𝟭 C) P (F := F ⋙ P) (G := F) (Iso.refl _)
    (fun I _ ↦ definition_3_48_injective F I) q

theorem after_boundary {C₀ : ShortComplex C} (h : C₀.ShortExact) (q : ℕ) :
    derivedBoundary (F ⋙ P) h q ≫ (after F P (q+1)).hom.app C₀.X₁ =
      (after F P q).hom.app C₀.X₃ ≫ P.map (derivedBoundary F h q) :=
  derived_boundary (𝟭 C) P (F := F ⋙ P) (G := F) (Iso.refl _)
    (fun I _ ↦ definition_3_48_injective F I) h q

theorem after_zero (X : C) :
    (after F P 0).hom.app X ≫ P.map (F.rightDerivedZeroIsoSelf.hom.app X) =
      (F ⋙ P).rightDerivedZeroIsoSelf.hom.app X :=
  (zero (𝟭 C) P (F := F ⋙ P) (G := F) (Iso.refl _)
    (fun I _ ↦ definition_3_48_injective F I) X).trans (Category.comp_id _)

theorem after_injective (I : InjectiveResolution X) (q : ℕ) :
    (after F P q).hom.app X ≫ P.map (I.isoRightDerivedObj F q).hom =
      (I.isoRightDerivedObj (F ⋙ P) q).hom ≫ (classIso P (applied F I.cocomplex) q).hom := by
  let φ : applied (𝟭 C) I.cocomplex ⟶ I.cocomplex := 𝟙 _
  have hl := compare_link (𝟭 C) P (F := F ⋙ P) (G := F) (Iso.refl _)
    (fun I _ ↦ definition_3_48_injective F I) I I φ (Category.comp_id _) q
  have he : link (𝟭 C) P (F := F ⋙ P) (G := F) (Iso.refl _) φ =
      𝟙 (applied (F ⋙ P) I.cocomplex) := by
    apply HomologicalComplex.hom_ext
    intro i
    change 𝟙 _ ≫ P.map (F.map (𝟙 _)) = 𝟙 _
    rw [F.map_id,P.map_id,Category.id_comp]
  erw [he,homologyMap_id,Category.id_comp] at hl
  exact hl

theorem acyclic_after (h : definition_3_48 F X) : definition_3_48 (F ⋙ P) X := by
  intro q hq
  exact (P.map_isZero (h q hq)).of_iso ((after F P q).app X)

theorem acyclic_iff [P.Faithful] : definition_3_48 (F ⋙ P) X ↔ definition_3_48 F X := by
  refine ⟨?_,acyclic_after F P⟩
  intro h q hq
  have ht : IsZero (P.obj ((F.rightDerived q).obj X)) :=
    (h q hq).of_iso ((after F P q).app X).symm
  apply (IsZero.iff_id_eq_zero _).mpr
  apply P.map_injective
  exact ht.eq_of_src _ _

theorem after_resolution {K : CochainComplex C ℕ} {a : X ⟶ K.X 0}
    (h : IsAcyclicResolution F K a) : IsAcyclicResolution (F ⋙ P) K a :=
  ⟨h.mono,h.first,h.exact,fun i ↦ acyclic_after F P (h.acyclic i)⟩

theorem after_canonical {K : CochainComplex C ℕ} {a : X ⟶ K.X 0}
    (h : IsAcyclicResolution F K a) (q : ℕ) :
    (after F P q).hom.app X ≫ P.map (canonical F h q).hom =
      (canonical (F ⋙ P) (after_resolution F P h) q).hom ≫ (classIso P (applied F K) q).hom := by
  have hs := derived_eq (𝟭 C) P (F := F ⋙ P) (G := F) (Iso.refl _)
    (after_resolution F P h) h (fun I _ ↦ definition_3_48_injective F I) q
  have he : (after F P q).app X = comparison (𝟭 C) P (F := F ⋙ P) (G := F) (Iso.refl _)
      (after_resolution F P h) h q := hs
  have hi : ((NatIso.mapHomologicalComplex (Iso.refl (F ⋙ P)) _).app K).hom =
      𝟙 (applied (F ⋙ P) K) := rfl
  rw [← Iso.app_hom,he,comparison_eq,transport,Iso.trans_hom,homologyMapIso_hom,
    hi,homologyMap_id]
  erw [Category.id_comp]
  rfl

end ANNS.ChapterII.DerivedSquare
