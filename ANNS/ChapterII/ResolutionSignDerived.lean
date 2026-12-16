module

public import ANNS.ChapterII.ResolutionSignCompute

/-! # ANNS II.3.49 and A.1.5. The sign in a connecting homomorphism. -/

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
variable [EnoughInjectives C] (S : Row C)

namespace Extension
variable {S} {b : Lift (left S).cocomplex K i} {t : S.val.X₂ ⟶ K.X i} (a : Extension b t)


variable (F : C ⥤ D) [F.Additive]

theorem positive (n j : ℕ) (e : i+(n+1)=j) :
    derivedBoundary F S.property (n+1) ≫
        ((left S).isoRightDerivedObj F (n+1+1)).hom ≫ (b.map F).onH (n+1) j e =
      (-1 : ℤ) ^ (n+1+1) •
        (((right S).isoRightDerivedObj F (n+1)).hom ≫ (a.step.map F).onH n j (by omega)) := by
  change boundary F S (n+1) ≫ (compareLeft F S (n+1+1)).hom ≫ _ =
    _ • ((compareRight F S (n+1)).hom ≫ _)
  rw [← Category.assoc, compare_boundary, Category.assoc, ← Preadditive.comp_zsmul]
  congr 1
  rw [← cancel_epi ((imageSequence F S).X₃.homologyπ (n+1)), a.δ_onH F (n+1) j e,
    Preadditive.comp_zsmul]
  exact congrArg ((-1 : ℤ) ^ (n+1+1) • ·)
    ((a.step.map F).π_onH n j (by omega)).symm

theorem degree_zero :
    connectingZero F S.property ≫
        ((left S).isoRightDerivedObj F 1).hom ≫ (b.map F).onH 0 i rfl =
      -((right S).toRightDerivedZero' F ≫
        (a.step.map F).cycles 0 (i+1) rfl ≫ (applied F K).homologyπ (i+1)) := by
  change (F.toRightDerivedZero.app _ ≫ boundary F S 0) ≫ (compareLeft F S (0+1)).hom ≫ _ = _
  rw [Category.assoc, ← Category.assoc (boundary F S 0), compare_boundary, Category.assoc,
    (right S).toRightDerivedZero_eq F]
  change (_ ≫ (imageSequence F S).X₃.homologyπ 0 ≫ (compareRight F S 0).inv) ≫ _ = _
  rw [Category.assoc,Category.assoc, Iso.inv_hom_id_assoc, a.δ_onH F 0 i rfl,
    pow_one, neg_one_smul, Preadditive.comp_neg]

variable [PreservesFiniteLimits F]

theorem step_cycles (z : S.val.X₃ ⟶ K.cycles (i+1))
    (hz : S.val.g ≫ z ≫ K.iCycles (i+1) = t ≫ K.d i (i+1)) :
    (right S).toRightDerivedZero' F ≫ (a.step.map F).cycles 0 (i+1) rfl =
      F.map z ≫ (cyclesComparison F K (i+1)).hom := by
  have := S.property.epi_g
  have e : (right S).ι.f 0 ≫ a.step.f 0 (i+1) rfl = z ≫ K.iCycles (i+1) := by
    rw [← cancel_epi S.val.g,a.step_start,hz]
  rw [← cancel_mono ((applied F K).iCycles (i+1)), Category.assoc, Lift.cycles_i,
    Category.assoc (F.map z), cyclesComparison_i]
  change (right S).toRightDerivedZero' F ≫
    ((F.mapHomologicalComplex _).obj (right S).cocomplex).iCycles 0 ≫ F.map _ = _
  rw [← Category.assoc, InjectiveResolution.toRightDerivedZero'_comp_iCycles, ← F.map_comp,
    e, F.map_comp]

end Extension

end ANNS.ChapterII.ResolutionSign
