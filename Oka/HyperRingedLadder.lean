module

public import Oka.HyperComplexPullSequence
public import Oka.HyperRingedChange

/-! The base change transformation on a short sequence of complexes is a ladder of the ensuing long sequences whenever both coefficient sequences are exact. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Oka.Grauert.DerivedSections Oka.Grauert.Serre
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 133000
universe w w' w₁ w₂
open BaseSquare DerivedCategory
attribute [local instance] Hyper.direct_left Hyper.direct_comparison
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {σ : Ringed.Arrow R S f} {τ : Ringed.Arrow R' S' g}
variable {η : Ringed.Arrow R' R h} {κ : Ringed.Arrow S' S k}
variable (sq : BaseSquare.Commutes σ τ η κ)
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable [HasDerivedCategory.{w'} (SheafOfModules.{0} S)]
variable [HasDerivedCategory.{w₁} (SheafOfModules.{0} R')]
variable [HasDerivedCategory.{w₂} (SheafOfModules.{0} S')]
attribute [local instance] back_additive
variable {K L : CochainComplex.Plus (SheafOfModules.{0} R)}
attribute [local instance] complex_additive
open Hyper.Exchange
variable (A : ShortComplex (CochainComplex.Plus (SheafOfModules.{0} R)))

def backDiagram (η : Ringed.Arrow R' R h) :
    Diagram (direct η) A (mappedSeq (Ringed.back η) A) where
  left := cochainUnit η A.X₁
  middle := cochainUnit η A.X₂
  right := cochainUnit η A.X₃
  fst := cochainUnit_natural η A.f
  snd := cochainUnit_natural η A.g

variable (a : (forgetSeq A).ShortExact)
variable (b : (forgetSeq (mappedSeq (Ringed.back η) A)).ShortExact)

def changeLadder :
    Ladder ((longRow (direct σ) A a).map (Ringed.back κ))
      (longRow (direct τ) (mappedSeq (Ringed.back η) A) b) :=
  (backDiagram A η).transposed (directSquare sq) a b (Ringed.adjunction κ)

include b in
theorem baseChange_middle (t : ((longRow (direct σ) A a).map (Ringed.back κ)).Exact)
    (l : ∀ n, IsIso (baseChange sq A.X₁ n)) (r : ∀ n, IsIso (baseChange sq A.X₃ n)) (n : ℤ) :
    IsIso (baseChange sq A.X₂ n) :=
  (changeLadder sq A a b).middle_iso t (long_exact _ _ _) n l r

include b in
theorem baseChange_left (t : ((longRow (direct σ) A a).map (Ringed.back κ)).Exact)
    (m : ∀ n, IsIso (baseChange sq A.X₂ n)) (r : ∀ n, IsIso (baseChange sq A.X₃ n)) (n : ℤ) :
    IsIso (baseChange sq A.X₁ n) :=
  (changeLadder sq A a b).left_iso t (long_exact _ _ _) n m r

include b in
theorem baseChange_right (t : ((longRow (direct σ) A a).map (Ringed.back κ)).Exact)
    (l : ∀ n, IsIso (baseChange sq A.X₁ n)) (m : ∀ n, IsIso (baseChange sq A.X₂ n)) (n : ℤ) :
    IsIso (baseChange sq A.X₃ n) :=
  (changeLadder sq A a b).right_iso t (long_exact _ _ _) n l m
end Oka.Grauert.Hyper.Exchange
