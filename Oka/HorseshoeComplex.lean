module

public import Oka.HorseshoeTwist

/-! The triangular differential and degreewise split cochain sequence. -/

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


abbrev term (I : InjectiveResolution A) (J : InjectiveResolution Z) (n : ℕ) :=
  I.cocomplex.X n ⊞ J.cocomplex.X n

def block (n : ℕ) : term I J n ⟶ term I J (n+1) :=
  biprod.lift (biprod.fst ≫ diff I n + biprod.snd ≫ T.t n)
    (biprod.snd ≫ diff J n)

@[reassoc] theorem block_fst (n : ℕ) :
    block T n ≫ biprod.fst = biprod.fst ≫ diff I n + biprod.snd ≫ T.t n :=
  biprod.lift_fst _ _

@[reassoc (attr := simp)] theorem block_snd (n : ℕ) :
    block T n ≫ biprod.snd = biprod.snd ≫ diff J n :=
  biprod.lift_snd _ _

@[reassoc (attr := simp)] theorem inl_block (n : ℕ) :
    biprod.inl ≫ block T n = diff I n ≫ biprod.inl := by
  ext <;> simp [block_fst,Preadditive.comp_add]

theorem sq (n : ℕ) : block T n ≫ block T (n+1) = 0 := by
  have e := T.square n
  unfold Step at e
  apply biprod.hom_ext
  · rw [assoc,block_fst,Preadditive.comp_add,block_fst_assoc,block_snd_assoc,
      Preadditive.add_comp,assoc,diff_sq,comp_zero,zero_add,assoc,e,
      Preadditive.comp_neg,add_neg_cancel,zero_comp]
  · simp

def middle := CochainComplex.of (term I J) (block T) (sq T)

@[simp] theorem middle_d (n : ℕ) : (middle T).d n (n+1) = block T n :=
  CochainComplex.of_d _ _ _

def left : I.cocomplex ⟶ middle T where
  f _ := biprod.inl
  comm' i j h := by
    change i + 1 = j at h
    subst j
    exact (middle_d T i).symm ▸ inl_block T i

def right : middle T ⟶ J.cocomplex where
  f _ := biprod.snd
  comm' i j h := by
    change i + 1 = j at h
    subst j
    rw [middle_d]
    exact (block_snd T i).symm

@[simp] theorem left_f (n : ℕ) : (left T).f n = biprod.inl := rfl
@[simp] theorem right_f (n : ℕ) : (right T).f n = biprod.snd := rfl

def row : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (left T) (right T) (by ext n; simp)

end Oka.Grauert.Horseshoe
