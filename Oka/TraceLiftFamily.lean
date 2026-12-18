module

public import Oka.TraceLiftLevels
public import Oka.FibreTensorCyclicMap

/-! Realization of the old finite layers with their exact quotient maps and the scalar formula on cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase StalkModule RegularSequence IdealFamily TraceTensor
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
variable [T2Space Y] (b : Atlas B)
open TraceFormal TraceTower StalkRing

variable (M : SheafOfModules.{0} R)

abbrev layer (n : ℕ) := trace f p (piece u d (pointIdeal D p) M n)

abbrev reduce (n : ℕ) : trace f p M ⟶ layer u p d M n :=
  traceMap f p (π u d (pointIdeal D p) M n)

abbrev lower {n m : ℕ} (e : n ≤ m) : layer u p d M m ⟶ layer u p d M n :=
  traceMap f p (transition u d M (point_local D b p) e)

theorem reduce_lower {n m : ℕ} (e : n ≤ m) :
    reduce u p d M m ≫ lower u p d b M e = reduce u p d M n := by
  unfold reduce lower traceMap CompactTrace.map
  rw [← Functor.map_comp,← Functor.map_comp,TraceTower.project]

def family (n : ℕ) :
    let _ := ring D p
    (stalk S p ⧸ maximal D p ^ n) → (trace f p M ⟶ layer u p d M n) :=
  let _ := ring D p
  FibreTensor.cyclic (maximal D p ^ n) (reduce u p d M n) (TraceTensor.action u.σ p D d M q)

include b in
theorem family_stalks (n : ℕ) :
    let _ := ring D p
    FibreTensor.Stalks (TraceTensor.action u.σ p D d M q) (family u q p d M n) := by
  let _ := ring D p
  exact FibreTensor.cyclic_stalks _ _ (at_power u q p d b M n)

include b in
theorem family_one (n : ℕ) :
    let _ := ring D p
    family u q p d M n 1 = reduce u p d M n := by
  let _ := ring D p
  exact FibreTensor.cyclic_one (at_power u q p d b M n)

theorem family_apply (n : ℕ) :
    let _ := ring D p
    ∀ y : stalk S p ⧸ maximal D p ^ n, ∀ x : H u.σ p M q,
      Sheaf.H.map (family u q p d M n y) q x =
        (levels u q p d b M).send n (FibreTensor.rep (maximal D p ^ n) y • x) := by
  let _ := ring D p
  intro _ y x
  unfold family FibreTensor.cyclic
  rw [Sheaf.H.map_comp_apply]
  rfl
end Oka.Grauert.TraceLift
