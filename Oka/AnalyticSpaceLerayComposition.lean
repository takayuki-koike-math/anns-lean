module

public import Oka.AnalyticSpaceLerayClasses
public import Oka.AnalyticSpaceLerayDiagonal

/-! A split Leray theorem for actual higher direct images, expressed as a finite diagonal of iterated direct images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Horseshoe


namespace LeraySplitting
variable {W X Y Z : AnalyticSpace} (f : X ⟶ Y) (k : Y ⟶ Z)
variable (M : SheafOfModules.{0} X.R)

def iterated (p q : ℕ) : SheafOfModules.{0} Z.R :=
  (image k p).obj ((image f q).obj M)

def degreeZero :
    (image (f ≫ k) 0).obj M ≅ iterated f k M 0 0 :=
  (Grauert.zeroth (f ≫ k).lift.σ M) ≪≫
    (direct k.lift.σ).mapIso (Grauert.zeroth f.lift.σ M).symm ≪≫
      (Grauert.zeroth k.lift.σ _).symm

def degreeOne (h : HasLifts f M) :
    (image (f ≫ k) 1).obj M ≅ diagonal (iterated f k M) 1 :=
  first k h.first ≪≫ biprod.mapIso ((image k 1).mapIso (Grauert.zeroth f.lift.σ M).symm)
    (Grauert.zeroth k.lift.σ _).symm

def head (q : ℕ) (h : HasLifts f M) :
    iterated f k (Q M) (q+1) 0 ≅
      iterated f k M (q+1+1) 0 ⊞ iterated f k M (q+1) 1 :=
  (image k (q+1)).mapIso (Grauert.zeroth f.lift.σ (Q M)) ≪≫
    next k h.first q ≪≫ biprod.mapIso
      ((image k (q+1+1)).mapIso (Grauert.zeroth f.lift.σ M).symm) (Iso.refl _)

def regroup (q : ℕ) (h : HasLifts f M) :
    diagonal (iterated f k (Q M)) (q+1) ≅ diagonal (iterated f k M) (q+1+1) :=
  expand (F := iterated f k (Q M)) (G := fun p n => iterated f k M p (n+1))
    q (head f k M q h) (fun p n => (image k p).mapIso (higherShift f M n))

def composition (M : SheafOfModules.{0} X.R) (h : HasLifts f M) :
    ∀ n, (image (f ≫ k) n).obj M ≅ diagonal (iterated f k M) n
  | 0 => degreeZero f k M
  | 1 => degreeOne f k M h
  | q+2 => (higherShift (f ≫ k) M q).symm ≪≫
      composition (Q M) h.next (q+1) ≪≫ regroup f k M q h
end LeraySplitting
end Oka.Grauert.AnalyticSpace
