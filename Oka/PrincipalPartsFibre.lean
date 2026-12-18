module

public import Oka.PrincipalPartsJet
public import Oka.AnalyticSpacePasteUnit
public import Oka.AnalyticSpaceBaseFinite
public import Oka.AnalyticSpaceCohomologyFibreBeta

/-! Residue of the degree-zero finite image on a closed neighbourhood, in terms of an actual fibre of the original map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 65000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}

abbrev directCut (p : W ⟶ X) (P : ClosedIdeal W) (N : SheafOfModules.{0} W.R) :=
  (image (P.inclusion ≫ p) 0).obj ((pull P.inclusion).obj N)

def pull_swap (P : ClosedIdeal W) (j : U ⟶ W) (N : SheafOfModules.{0} W.R) :
    (pull (P.map j)).obj ((pull P.inclusion).obj N) ≅
      (pull (P.inverse j).inclusion).obj ((pull j).obj N) :=
  (pullCompose P.inclusion (P.map j) N).symm ≪≫
    eqToIso (congrArg (fun t => (pull t).obj N) (P.square j).symm) ≪≫
    pullCompose j (P.inverse j).inclusion N

variable (P : ClosedIdeal W) (sq : IsPullback j g p (pointIn x))
variable (aP : IsProperMap (P.inclusion ≫ p).base)
  (iP : Function.Injective (P.inclusion ≫ p).base)
  (m : Coherent W.R N)

include sq aP iP m in
theorem finite_test : IsIso (change ((P.isPullback j).flip.paste_vert sq) 0
    ((pull P.inclusion).obj N)) :=
  finite_change _ _ aP (UnitMap.finite_of_injective _ aP iP) (coherent_pull _ m) _

def testEquiv {i : U ⟶ W} {b : U ⟶ pt} {r : W ⟶ X} (u : IsPullback i b r (pointIn x))
    (A : SheafOfModules.{0} W.R) (B : SheafOfModules.{0} U.R)
    (t : IsIso (change u 0 A)) (w : (pull i).obj A ≅ B) :
    Forster.fibre ((image r 0).obj A) x ≃ₗ[ℂ] ↥(Cohomology.H U B 0) :=
  (LinearEquiv.ofBijective (Cohomology.fibreBeta u A 0 star)
    ((Cohomology.fibreBeta_bijective u A 0 star).mpr t)).trans
    (Cohomology.coefficientEquiv U 0 w)

def finite_equiv (P : ClosedIdeal W) (sq : IsPullback j g p (pointIn x))
    (aP : IsProperMap (P.inclusion ≫ p).base) (iP : Function.Injective (P.inclusion ≫ p).base)
    (m : Coherent W.R N) :
    Forster.fibre (directCut p P N) x ≃ₗ[ℂ] ↥(cut (P.inverse j) ((pull j).obj N)) :=
  testEquiv ((P.isPullback j).flip.paste_vert sq)
    ((pull P.inclusion).obj N) ((pull (P.inverse j).inclusion).obj ((pull j).obj N))
    (finite_test P sq aP iP m) (pull_swap P j N)
end Oka.Grauert.AnalyticSpace.PrincipalParts
