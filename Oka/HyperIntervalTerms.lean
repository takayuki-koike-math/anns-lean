module

public import Oka.HyperSpectralObject

/-! A degree window for the decreasing filtration by cochain degree. Reversing the degree gives an increasing EInt index. -/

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

def active (a b : EInt) (n : ℤ) : Prop := a ≤ ((-n : ℤ) : EInt) ∧ ((-n : ℤ) : EInt) < b

def term (a b : EInt) (n : ℤ) : C := if active a b n then K.X n else 0

theorem on_eq (h : active a b i) : term K a b i = K.X i :=
  ite_eq_left h

theorem off_zero (h : ¬ active a b i) : IsZero (term K a b i) := by
  unfold term
  rw [ite_eq_right h]
  exact isZero_zero _

def into (a b : EInt) (n : ℤ) : term K a b n ⟶ K.X n :=
  if h : active a b n then eqToHom (on_eq K h) else 0

def onto (a b : EInt) (n : ℤ) : K.X n ⟶ term K a b n :=
  if h : active a b n then eqToHom (on_eq K h).symm else 0

@[reassoc (attr := simp)]
theorem into_onto (a b : EInt) (n : ℤ) : into K a b n ≫ onto K a b n = 𝟙 _ := by
  by_cases h : active a b n
  · simp [into,onto,h]
  · exact (off_zero K h).eq_of_src _ _

@[reassoc]
theorem onto_into (h : active a b i) : onto K a b i ≫ into K a b i = 𝟙 _ := by
  simp [into,onto,h]

def termIso (h : active a b i) : term K a b i ≅ K.X i :=
  ⟨into K a b i,onto K a b i,into_onto _ _ _ _,onto_into _ h⟩
end Oka.Grauert.Hyper.Terms
