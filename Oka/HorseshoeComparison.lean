module

public import Oka.HorseshoeDifference
public import Oka.HorseshoeRows

/-! Any morphism of short exact sequences has a simultaneous comparison of the chosen injective horseshoes. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open scoped Classical
namespace Oka.Grauert.Horseshoe
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex C} {A Z : C}
variable {I : InjectiveResolution S.X₁} {J : InjectiveResolution S.X₃}
variable (T : Twist S I J)
variable {S' : ShortComplex C} {I' : InjectiveResolution S'.X₁} {J' : InjectiveResolution S'.X₃}
variable (T' : Twist S' I' J') (a : S ⟶ S')
open InjectiveResolution


variable (w : ∀ n, J.cocomplex.X n ⟶ I'.cocomplex.X n)

def mapAt (n : ℕ) : (middle T).X n ⟶ (middle T').X n :=
  biprod.lift (biprod.fst ≫ (desc a.τ₁ I' I).f n + biprod.snd ≫ w n)
    (biprod.snd ≫ (desc a.τ₃ J' J).f n)

theorem mapAt_left (n : ℕ) :
    (desc a.τ₁ I' I).f n ≫ (left T').f n = (left T).f n ≫ mapAt T T' a w n := by
  apply biprod.hom_ext <;> simp [mapAt,Preadditive.comp_add]

theorem mapAt_right (n : ℕ) :
    mapAt T T' a w n ≫ (right T').f n = (right T).f n ≫ (desc a.τ₃ J' J).f n :=
  biprod.lift_snd _ _

theorem mapAt_aug (hw : S.g ≫ aug J ≫ w 0 = a.τ₂ ≫ T'.a - T.a ≫ (desc a.τ₁ I' I).f 0) :
    middleAug T ≫ mapAt T T' a w 0 = a.τ₂ ≫ middleAug T' := by
  apply biprod.hom_ext
  · simp [mapAt,middleAug,Preadditive.comp_add,hw]
  · have e : aug J ≫ (desc a.τ₃ J' J).f 0 = a.τ₃ ≫ aug J' := desc_commutes_zero _ _ _
    simp [mapAt,middleAug,e]
    rw [← assoc,a.comm₂₃.symm,assoc]

variable (hw : ∀ n, diff J n ≫ w (n+1) = w n ≫ diff I' n + discrepancy T T' a n)

include hw in
theorem mapAt_d (n : ℕ) :
    mapAt T T' a w n ≫ block T' n = block T n ≫ mapAt T T' a w (n+1) := by
  apply biprod.hom_ext
  · apply biprod.hom_ext'
    · simp [mapAt,block,Preadditive.comp_add,Preadditive.add_comp,diff]
    · simp only [mapAt,block,assoc,biprod.lift_fst,
        Preadditive.comp_add,Preadditive.add_comp,biprod.lift_fst_assoc,
        biprod.lift_snd_assoc,biprod.inr_fst_assoc,biprod.inr_snd_assoc,
        zero_comp,zero_add]
      rw [hw,discrepancy]
      abel
  · simp [mapAt,block,diff]

def middleMap : middle T ⟶ middle T' where
  f := mapAt T T' a w
  comm' i j h := by
    change i + 1 = j at h
    subst j
    rw [middle_d,middle_d]
    exact mapAt_d T T' a w hw i

theorem compare (h : S.ShortExact) :
    ∃ b : row T ⟶ row T', b.τ₁ = desc a.τ₁ I' I ∧ b.τ₃ = desc a.τ₃ J' J ∧
      middleAug T ≫ b.τ₂.f 0 = a.τ₂ ≫ middleAug T' := by
  obtain ⟨v,hv⟩ := start_fill T T' a h
  obtain ⟨w,hw,he⟩ := fill I' J _ (discrepancy_step T T' a) v (compatible_start T T' a h hv)
  refine ⟨ShortComplex.homMk (desc a.τ₁ I' I) (middleMap T T' a w he)
    (desc a.τ₃ J' J) ?_ ?_,rfl,rfl,mapAt_aug T T' a w (by rw [hw]; exact hv)⟩
  · ext n
    exact mapAt_left T T' a w n
  · ext n
    exact mapAt_right T T' a w n

end Oka.Grauert.Horseshoe
