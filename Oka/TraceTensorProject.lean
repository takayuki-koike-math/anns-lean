module

public import Oka.TraceTensorModule

/-! Kernel of the geometric coefficient projection at a point of the underlying fibre. -/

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
theorem maximal_kernel (M : SheafOfModules.{0} R) (w : pointModule u p d x M) :
    TraceTensor.project u p d x (toClosed u d {p} M) w = 0 ↔
      w ∈ StalkRing.maximal D p • (⊤ : Submodule (StalkRing.stalk S p) (pointModule u p d x M)) := by
  have h := project_kernel u p d x
    (TraceIdeal.presents d M ((point_local D b p).pulled u)) w
  rw [pointIdeal,along_point] at h
  exact h

include b in
theorem power_kernel (M : SheafOfModules.{0} R) (n : ℕ) (w : pointModule u p d x M) :
    let _ := StalkRing.ring D p
    TraceTensor.project u p d x (π u d (pointIdeal D p) M n) w = 0 ↔
      w ∈ StalkRing.maximal D p ^ n •
        (⊤ : Submodule (StalkRing.stalk S p) (pointModule u p d x M)) := by
  let _ := StalkRing.ring D p
  have h := project_kernel u p d x
    (TraceIdeal.presents d M (((point_local D b p).pow D n).pulled u)) w
  have l : IdealFamily.power D (pointIdeal D p) n p = StalkRing.maximal D p ^ n := by
    change Components.along D {p} p ^ n = _
    rw [along_point]
  rw [l] at h
  exact h
end Oka.Grauert.TraceTensor
