module

public import Oka.HyperWindowSequence

/-! Brutal truncation at an integer and its two short exact sequences, one removing the last degree and one removing the infinite tail. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 123000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : CochainComplex.Plus C)
variable {a b c : EInt}
open Hyper.Exchange
variable (m : ℤ)

abbrev prefixTo := window K ((-m : ℤ) : EInt) ⊤

abbrev beyond := window K ⊥ ((-m : ℤ) : EInt)

theorem adjacent (m : ℤ) : ((-m : ℤ) : EInt) ≤ ((-(m-1) : ℤ) : EInt) := by
  simp

theorem one_at (m : ℤ) : singletonBand ((-m : ℤ) : EInt) ((-(m-1) : ℤ) : EInt) m := by
  intro j
  simp [active]
  omega

abbrev lastCut := windowSequence K (adjacent m) le_top

abbrev upperCut := windowSequence K (b := ((-m : ℤ) : EInt)) bot_le le_top

theorem last_split : SplitDegrees (lastCut K m) :=
  window_split K (adjacent m) le_top

theorem upper_split : SplitDegrees (upperCut K m) :=
  window_split K bot_le le_top

def lastIso : (lastCut K m).X₁ ≅ (place C m).obj (K.obj.X m) :=
  oneWindow K (one_at m)

theorem prefix_zero (l : ℤ) [K.obj.IsStrictlyGE l] (h : m < l) :
    IsZero (prefixTo K m) := by
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  ext i : 1
  by_cases t : active ((-m : ℤ) : EInt) ⊤ i
  · have e : -m ≤ -i := by simpa using t.1
    exact ((K.obj.isZero_of_isStrictlyGE l i (by omega)).of_iso (termIso K.obj t)).eq_of_src _ _
  · exact (off_zero K.obj t).eq_of_src _ _

theorem beyond_ge : (beyond K m).obj.IsStrictlyGE (m+1) := by
  apply (CochainComplex.isStrictlyGE_iff _ _).mpr
  intro i e
  apply off_zero
  intro v
  have h : -i < -m := by simpa using v.2
  omega
end Oka.Grauert.Hyper.Terms
