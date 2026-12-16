module

public import ANNS.ChapterII.ResolutionSignStep
public import ANNS.ChapterII.ResolutionSignBoundary

/-! # ANNS II.3.49 and A.1.5. One dimension shift on arbitrary coefficients. -/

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

theorem differential (n j : ℕ) (e : i+n=j) :
    (middle S).cocomplex.d n (n+1) ≫ a.u (n+1) (j+1) (by omega) =
      a.u n j e ≫ K.d j (j+1) +
      (-1 : ℤ) ^ (n+1) • ((second S).f n ≫ a.step.f n (j+1) (by omega)) := by
  change _ = _ + _ • ((second S).f n ≫ a.v n (j+1) (by omega))
  rw [a.second_v n j e,smul_smul,pow_succ',mul_assoc,← mul_pow,
    neg_mul_neg,one_mul,one_pow,mul_one,neg_one_smul]
  abel

variable (F : C ⥤ D) [F.Additive]

theorem cycle_eq (n j : ℕ) (e : i+n=j)
    (x₂ : (applied F (right S).cocomplex).cycles n ⟶ (imageSequence F S).X₂.X n)
    (x₁ : (applied F (right S).cocomplex).cycles n ⟶ (applied F (left S).cocomplex).cycles (n+1))
    (h₂ : x₂ ≫ F.map ((second S).f n) = (applied F (right S).cocomplex).iCycles n)
    (h₁ : x₁ ≫ (applied F (left S).cocomplex).iCycles (n+1) ≫ F.map ((first S).f (n+1)) =
        x₂ ≫ F.map ((middle S).cocomplex.d n (n+1))) :
    x₁ ≫ (b.map F).cycles (n+1) (j+1) (by omega) =
      (x₂ ≫ F.map (a.u n j e)) ≫ (applied F K).toCycles j (j+1) +
        (-1 : ℤ) ^ (n+1) • (a.step.map F).cycles n (j+1) (by omega) := by
  rw [← cancel_mono ((applied F K).iCycles (j+1)), Category.assoc, Lift.cycles_i,
    Preadditive.add_comp, Category.assoc _ ((applied F K).toCycles _ _), toCycles_i,
    Preadditive.zsmul_comp, Lift.cycles_i]
  simp only [Lift.map, applied, Functor.mapHomologicalComplex_obj_d]
  rw [← a.restrict (n+1) (j+1) (by omega), F.map_comp, ← Category.assoc _ (F.map ((first S).f _)),
    ← Category.assoc x₁, h₁, Category.assoc x₂, ← F.map_comp, a.differential n j e,
    F.map_add, F.map_zsmul, F.map_comp, F.map_comp, Preadditive.comp_add, Preadditive.comp_zsmul,
    ← Category.assoc x₂ (F.map ((second S).f n)), h₂, Category.assoc]

theorem δ_onH (n j : ℕ) (e : i+n=j) :
    (imageSequence F S).X₃.homologyπ n ≫ (image_shortExact S F).δ n (n+1) rfl ≫
        (b.map F).onH n j e =
      (-1 : ℤ) ^ (n+1) •
        ((a.step.map F).cycles n (j+1) (by omega) ≫ (applied F K).homologyπ (j+1)) := by
  obtain ⟨x₂,x₁,h₂,h₁,hd⟩ := representatives S F n
  rw [← Category.assoc, hd, Category.assoc]
  change x₁ ≫ (applied F (left S).cocomplex).homologyπ (n+1) ≫ _ = _
  rw [Lift.π_onH, ← Category.assoc, a.cycle_eq F n j e x₂ x₁ h₂ h₁, Preadditive.add_comp,
    Category.assoc _ ((applied F K).toCycles _ _), toCycles_comp_homologyπ, comp_zero, zero_add,
    Preadditive.zsmul_comp]

end Extension

end ANNS.ChapterII.ResolutionSign
