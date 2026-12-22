module

public import Oka.HyperComplexPullSequence
public import Oka.HyperTermBounds
public import Oka.HyperIntervalSingle
public import Oka.HyperPlacement

/-! Degreewise split short exact sequences for brutal windows, before passing to the derived category. -/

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

def windowSequence (l : a ≤ b) (r : b ≤ c) : ShortComplex (CochainComplex.Plus C) :=
  ShortComplex.mk
    (ObjectProperty.homMk (X := window K a b) (Y := window K a c) (move K.obj le_rfl r))
    (ObjectProperty.homMk (X := window K a c) (Y := window K b c) (move K.obj l le_rfl))
    (by apply ObjectProperty.hom_ext; exact (cut K.obj l r).zero)

theorem window_split (l : a ≤ b) (r : b ≤ c) : SplitDegrees (windowSequence K l r) :=
  fun n => ⟨split K.obj l r n⟩

def wholeWindow : window K ⊥ ⊤ ≅ K :=
  (CochainComplex.Plus.ι C).preimageIso (whole K)

def oneWindow {i : ℤ} (h : singletonBand a b i) :
    window K a b ≅ (place C i).obj (K.obj.X i) :=
  (CochainComplex.Plus.ι C).preimageIso (oneIso K.obj h)
end Oka.Grauert.Hyper.Terms
