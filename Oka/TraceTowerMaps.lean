module

public import Oka.TraceTowerCompletion

/-! Simultaneous morphisms of towers: coefficients covariantly and ideals by inclusion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceIdeal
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
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}
variable {Z : Ideals S} {F : SheafOfModules.{0} R} {i j n m : ℕ}

variable (v : M ⟶ N) (k : Local Q) (e : P ≤ Q)

theorem monotone (e : P ≤ Q) (n : ℕ) : power D P n ≤ power D Q n := by
  intro y
  let _ := StalkRing.ring D y
  exact Ideal.pow_right_mono (e y) n

abbrev arrow (n : ℕ) : piece u d P M n ⟶ piece u d Q N n :=
  change u d v (k.pow D n) (monotone (D := D) e n)

theorem arrow_down (l : Local P) (r : n ≤ m) :
    arrow u d v k e m ≫ transition u d N k r =
      transition u d M l r ≫ arrow u d v k e n := by
  unfold arrow transition
  rw [comp,comp,Category.comp_id,Category.id_comp]

abbrev mapLevel (n : ℕ) :
    level u q p d P M n →ₗ[StalkRing.stalk S p] level u q p d Q N n :=
  induced u.σ p q (arrow u d v k e n)

theorem map_send (n : ℕ) (x : H u.σ p M q) :
    mapLevel u q p d v k e n (send u q p d P M n x) =
      send u q p d Q N n (induced u.σ p q v x) := by
  unfold mapLevel send arrow π
  rw [← induced_comp,comm,induced_comp]

theorem map_down (l : Local P) (r : n ≤ m) (x : level u q p d P M m) :
    down u q p d N k r (mapLevel u q p d v k e m x) =
      mapLevel u q p d v k e n (down u q p d M l r x) := by
  unfold mapLevel down
  rw [← induced_comp,arrow_down u d v k e l r,induced_comp]
end Oka.Grauert.TraceTower
