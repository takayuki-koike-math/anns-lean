module

public import ANNS.ChapterII.ResolutionSignCanonical

/-! # ANNS II.3.49 and A.1.5. Equality with the injective resolution comparison. -/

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

variable (I : InjectiveResolution A)
    (k : IsAcyclicResolution F I.cocomplex (I.ι.f 0))

theorem cycles_zero :
    F.map (k.augmentation F).hom ≫ (cyclesComparison F I.cocomplex 0).hom =
      I.toRightDerivedZero' F := by
  rw [← cancel_mono ((applied F I.cocomplex).iCycles 0),Category.assoc, cyclesComparison_i,
    ← F.map_comp,augmentation_i]
  exact (I.toRightDerivedZero'_comp_iCycles F).symm

theorem canonical_zero :
    (canonical F k 0).hom = (I.isoRightDerivedObj F 0).hom := by
  rw [← cancel_epi (F.toRightDerivedZero.app A),zero_compare,← Category.assoc, cycles_zero,
    I.toRightDerivedZero_eq F,Category.assoc,Category.assoc,Iso.inv_hom_id,
    Category.comp_id]
  rfl

theorem canonical_succ (n : ℕ) :
    (canonical F k (n+1)).hom = (I.isoRightDerivedObj F (n+1)).hom := by
  let J := injectiveResolution (I.cocomplex.cycles 0)
  let φ := InjectiveResolution.desc (k.augmentation F).inv I J
  have hφ : J.ι.f 0 ≫ φ.f 0 = (k.augmentation F).inv ≫ I.ι.f 0 := by
    simp [φ]
  have hι : J.ι.f 0 ≫ (Lift.fromMap φ).f 0 0 rfl = I.cocomplex.iCycles 0 := by
    rw [Lift.fromMap_f,hφ, ← cancel_epi (k.augmentation F).hom,
      Iso.hom_inv_id_assoc, augmentation_i]
  have e := shifted F k (fun _ ↦ inferInstance) n 0 n (zero_add n) J (Lift.fromMap φ) hι
  rw [Lift.onH_fromMap] at e
  have he : (F.rightDerived (n+1)).map (k.augmentation F).inv ≫
      (I.isoRightDerivedObj F (n+1)).hom = sign (n+1) • unsigned F k n 0 n (zero_add n) :=
    (definition_3_46_naturality F _ J I φ hφ (n+1)).trans e
  rw [positive_compare, ← he, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The normalization is forced already on injective resolutions. -/
theorem canonical_injective (q : ℕ) :
    canonical F k q = I.isoRightDerivedObj F q := by
  apply Iso.ext
  cases q with
  | zero => exact canonical_zero F I k
  | succ n => exact canonical_succ F I k n

/-- The canonical isomorphism is computed by *any* comparison to *any*
injective resolution. A comparison always exists by `lift_resolution`. -/
theorem canonical_lift (φ : K ⟶ I.cocomplex) (hφ : a ≫ φ.f 0 = I.ι.f 0) (q : ℕ) :
    (canonical F h q).hom ≫ homologyMap (appliedMap F φ) q =
      (I.isoRightDerivedObj F q).hom := by
  have e := canonical_naturality F h (injective_acyclic F I) φ (𝟙 A) (by simpa using hφ) q
  rw [CategoryTheory.Functor.map_id, Category.id_comp,canonical_injective] at e
  exact e.symm

end ANNS.ChapterII.ResolutionSign
