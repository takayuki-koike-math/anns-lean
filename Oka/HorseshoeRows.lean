module

public import Oka.HorseshoeComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! Exactness, preserved by every additive functor, and the augmentation on the middle term. -/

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


open HomologicalComplex

def splitting (n : ℕ) :
    ((row T).map (eval C (ComplexShape.up ℕ) n)).Splitting :=
  ⟨biprod.fst,biprod.inr,biprod.inl_fst,biprod.inr_snd,biprod.total⟩

theorem row_exact : (row T).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun n => (splitting T n).shortExact

variable {D : Type*} [Category* D] [Abelian D]

theorem map_exact (F : C ⥤ D) [F.Additive] :
    ((row T).map (F.mapHomologicalComplex (ComplexShape.up ℕ))).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  exact ((splitting T i).map F).shortExact

def middleAug : S.X₂ ⟶ (middle T).X 0 :=
  biprod.lift T.a (S.g ≫ aug J)

@[reassoc] theorem left_aug :
    S.f ≫ middleAug T = aug I ≫ (left T).f 0 := by
  apply biprod.hom_ext
  · simp [middleAug,T.left]
  · simp [middleAug]

@[reassoc (attr := simp)] theorem right_aug :
    middleAug T ≫ (right T).f 0 = S.g ≫ aug J :=
  biprod.lift_snd _ _

theorem middleAug_d : middleAug T ≫ (middle T).d 0 1 = 0 := by
  rw [middle_d]
  apply biprod.hom_ext
  · rw [assoc,block_fst,Preadditive.comp_add]
    simp only [middleAug,biprod.lift_fst_assoc,biprod.lift_snd_assoc,assoc,T.bottom,
      add_neg_cancel,zero_comp]
  · simp [middleAug]

def comparison : S ⟶ (row T).map (cyclesFunctor C (ComplexShape.up ℕ) 0) :=
  ShortComplex.homMk (I.cocomplex.liftCycles (i := 0) (aug I) 1 (by simp) (aug_diff I))
    ((middle T).liftCycles (i := 0) (middleAug T) 1 (by simp) (middleAug_d T))
    (J.cocomplex.liftCycles (i := 0) (aug J) 1 (by simp) (aug_diff J))
    (by
      rw [← cancel_mono ((middle T).iCycles 0)]
      simp [row,cyclesFunctor,left_aug])
    (by
      rw [← cancel_mono (J.cocomplex.iCycles 0)]
      simp [row,cyclesFunctor,middleAug])

end Oka.Grauert.Horseshoe
