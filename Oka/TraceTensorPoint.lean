module

public import Oka.TraceTensorReduction
public import Oka.TraceFormalPoint
public import Oka.FibreTensorPowers

/-! Closed coefficient reduction and power reductions on the ordinary trace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase StalkModule RegularSequence IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} {v : M ⟶ N}
variable (x : Fiber f p)

open TraceFormal TraceTower
variable [T2Space Y] (b : Atlas B)

include b in
theorem at_maximal (M : SheafOfModules.{0} R) :
    let _ := StalkRing.ring D p
    FibreTensor.Reduction (action u.σ p D d M q) (StalkRing.maximal D p)
      (traceMap f p (toClosed u d {p} M)) := by
  let _ := StalkRing.ring D p
  have e := reduction u q p d (P := pointIdeal D p)
    (TraceIdeal.presents d M ((point_local D b p).pulled u))
  rw [pointIdeal,along_point] at e
  exact e

include b in
theorem at_power (M : SheafOfModules.{0} R) (n : ℕ) :
    let _ := StalkRing.ring D p
    FibreTensor.Reduction (action u.σ p D d M q) (StalkRing.maximal D p ^ n)
      (traceMap f p (π u d (pointIdeal D p) M n)) := by
  let _ := StalkRing.ring D p
  have e := reduction u q p d
    (TraceIdeal.presents d M (((point_local D b p).pow D n).pulled u))
  have h : IdealFamily.power D (pointIdeal D p) n p = StalkRing.maximal D p ^ n := by
    change Components.along D {p} p ^ n = _
    rw [along_point]
  rw [h] at e
  exact e
end Oka.Grauert.TraceTensor
