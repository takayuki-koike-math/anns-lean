module

public import Oka.HyperIntervalTerms

/-! Restriction of the differential to a convex cochain window. Terms outside the window are zero. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 123000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : CochainComplex C ℤ)
variable {a b c d e f : EInt} {i j k : ℤ}

theorem rev_le (h : i ≤ j) : ((-j : ℤ) : EInt) ≤ ((-i : ℤ) : EInt) := by
  simpa using neg_le_neg h

theorem middle (h : active a b i) (v : active a b k) (l : i ≤ j) (r : j ≤ k) :
    active a b j :=
  ⟨v.1.trans (rev_le r),(rev_le l).trans_lt h.2⟩

def diff (a b : EInt) (i j : ℤ) :
    term K a b i ⟶ term K a b j :=
  into K a b i ≫ K.d i j ≫ onto K a b j

theorem off_shape (a b : EInt) (h : ¬(ComplexShape.up ℤ).Rel i j) :
    diff K a b i j = 0 := by
  rw [diff,K.shape _ _ h,zero_comp,comp_zero]

theorem square_zero (a b : EInt) (i j k : ℤ) :
    (ComplexShape.up ℤ).Rel i j → (ComplexShape.up ℤ).Rel j k →
    diff K a b i j ≫ diff K a b j k = 0 := by
  intro m n
  change i+1 = j at m
  change j+1 = k at n
  by_cases h : active a b i
  · by_cases g : active a b k
    · have e := middle (j := j) h g (by omega) (by omega)
      rw [diff,diff,assoc,assoc,onto_into_assoc K e,K.d_comp_d_assoc,zero_comp,comp_zero]
    · exact (off_zero K g).eq_of_tgt _ _
  · exact (off_zero K h).eq_of_src _ _

def interval (a b : EInt) : CochainComplex C ℤ where
  X := term K a b
  d := diff K a b
  shape _ _ := off_shape K a b
  d_comp_d' := square_zero K a b
end Oka.Grauert.Hyper.Terms
