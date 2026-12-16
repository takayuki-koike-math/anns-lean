module

public import ANNS.ChapterII.ResolutionSignExtension

/-! # ANNS II.3.49 and A.1.5. The signed differential of an extension. -/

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

/-- The obstruction to being a morphism factors through the right column.
The alternating sign converts anti-commutation into commutation. -/
def v (n j : ℕ) (e : i+1+n=j) : (right S).cocomplex.X n ⟶ K.X j :=
  sectionMap S n ≫ ((-1 : ℤ) ^ n •
    (a.u n (i+n) rfl ≫ K.d (i+n) j -
      (middle S).cocomplex.d n (n+1) ≫ a.u (n+1) j (by omega)))

theorem second_v (n p : ℕ) (e : i+n=p) :
    (second S).f n ≫ a.v n (p+1) (by omega) =
      (-1 : ℤ) ^ n • (a.u n p e ≫ K.d p (p+1) -
        (middle S).cocomplex.d n (n+1) ≫ a.u (n+1) (p+1) (by omega)) := by
  subst p
  unfold v
  rw [← Category.assoc, eq_sub_iff_add_eq'.mpr (splitting S n), Preadditive.sub_comp,
    Category.id_comp, Category.assoc, Preadditive.comp_zsmul, Preadditive.comp_sub,
    ← Category.assoc, a.restrict, b.comm, ← Category.assoc ((first S).f n),
    (first S).comm, Category.assoc, a.restrict, sub_self, smul_zero, comp_zero, sub_zero]

theorem v_comm (n j : ℕ) (e : i+1+n=j) :
    a.v n j e ≫ K.d j (j+1) =
      (right S).cocomplex.d n (n+1) ≫ a.v (n+1) (j+1) (by omega) := by
  obtain ⟨p,rfl⟩ : ∃ p, j=p+1 := ⟨i+n, by omega⟩
  have ep : i+n=p := by omega
  have := second_epi S n
  rw [← cancel_epi ((second S).f n), ← Category.assoc, a.second_v n p ep,
    ← Category.assoc ((second S).f n), (second S).comm, Category.assoc _ ((second S).f (n+1)),
    a.second_v (n+1) (p+1) (by omega)]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.sub_comp,
    Preadditive.comp_sub, Preadditive.comp_neg, Category.assoc, d_comp_d, d_comp_d_assoc, comp_zero, zero_comp,
    zero_sub, sub_zero, pow_succ, mul_neg_one, neg_smul, smul_neg]

def step : Lift (right S).cocomplex K (i+1) where
  f := a.v
  comm := a.v_comm

theorem step_start :
    S.val.g ≫ (right S).ι.f 0 ≫ a.step.f 0 (i+1) rfl = t ≫ K.d i (i+1) := by
  change S.val.g ≫ (right S).ι.f 0 ≫ a.v 0 (i+1) rfl = _
  rw [← Category.assoc, ← second_augmentation, Category.assoc, a.second_v 0 i rfl,
    pow_zero, one_smul, Preadditive.comp_sub, ← Category.assoc, a.start,
    ← Category.assoc, InjectiveResolution.ι_f_zero_comp_complex_d, zero_comp, sub_zero]

end Extension

end ANNS.ChapterII.ResolutionSign
