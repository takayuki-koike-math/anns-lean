module

public import ANNS.ChapterII.ResolutionSignInduction
public import ANNS.ChapterII.ResolutionToInjective

/-! # ANNS II.3.49 and A.1.5. Normalization and its two naturality properties. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.ResolutionSign

universe u v w z

open HomologicalComplex
variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type w} [Category.{z} D] [Abelian D]
    {I J K L : CochainComplex C ℕ} {i : ℕ}

open Horseshoe ResolutionCycles
variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {A : C} {a : A ⟶ K.X 0} (h : IsAcyclicResolution F K a)

/-- The normalization of II.3.49 that specializes to mathlib's
`InjectiveResolution.isoRightDerivedObj`. The unsigned isomorphism is retained
for arguments that use successive connecting homomorphisms directly. -/
def canonical (h : IsAcyclicResolution F K a) (q : ℕ) :
    (F.rightDerived q).obj A ≅ (applied F K).homology q where
  hom := sign q • (proposition_3_49 F h q).hom
  inv := sign q • (proposition_3_49 F h q).inv
  hom_inv_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, sign_sq, one_smul,
      Iso.hom_inv_id]
  inv_hom_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, sign_sq, one_smul,
      Iso.inv_hom_id]

theorem canonical_naturality {B : C} {b : B ⟶ L.X 0} (k : IsAcyclicResolution F L b)
    (φ : K ⟶ L) (f : A ⟶ B) (hφ : a ≫ φ.f 0 = f ≫ b) (q : ℕ) :
    (F.rightDerived q).map f ≫ (canonical F k q).hom =
      (canonical F h q).hom ≫ homologyMap (appliedMap F φ) q := by
  simp only [canonical,Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    proposition_3_49_naturality F h k φ f hφ q]

theorem canonical_change {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (α : F ⟶ G) (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution G K a) (q : ℕ) :
    (NatTrans.rightDerived α q).app A ≫ (canonical G k q).hom =
      (canonical F h q).hom ≫ homologyMap (DerivedChange.cochain α K) q := by
  simp only [canonical,Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    DerivedChange.proposition_3_49_change α h k q]

omit [PreservesFiniteLimits F] in
theorem augmentation_i :
    (h.augmentation F).hom ≫ K.iCycles 0 = a := by
  simp only [IsAcyclicResolution.augmentation,augmentationIso,asIso_hom,liftCycles_i]

theorem zero_compare :
    F.toRightDerivedZero.app A ≫ (canonical F h 0).hom =
      F.map (h.augmentation F).hom ≫ (cyclesComparison F K 0).hom ≫
        (applied F K).homologyπ 0 := by
  simp only [canonical,show sign 0 = 1 by rfl,one_smul, proposition_3_49,
    zeroCohomology,Iso.trans_hom,Iso.app_hom,CategoryTheory.Functor.mapIso_hom,asIso_hom]
  rw [← Category.assoc,CategoryTheory.Functor.rightDerivedZeroIsoSelf_inv_hom_id_app,
    Category.id_comp]

theorem positive_compare (n : ℕ) :
    (canonical F h (n+1)).hom =
      (F.rightDerived (n+1)).map (h.augmentation F).hom ≫
        (sign (n+1) • unsigned F h n 0 n (zero_add _)) := by
  rw [Preadditive.comp_zsmul]
  rfl

omit [PreservesFiniteLimits F] in
theorem injective_acyclic (I : InjectiveResolution A) :
    IsAcyclicResolution F I.cocomplex (I.ι.f 0) := by
  refine ⟨inferInstance,⟨_,I.exact₀⟩,?_,fun n ↦ definition_3_48_injective F _⟩
  exact fun i ↦ (I.cocomplex.exactAt_iff' i (i+1) (i+2) (by simp) (by simp)).mpr
    (I.exact_succ i)

end ANNS.ChapterII.ResolutionSign
