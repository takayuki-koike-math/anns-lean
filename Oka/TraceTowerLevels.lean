module

public import Oka.TraceTowerModule

/-! Truncations by powers of a local ideal and their natural projections on one fibre. -/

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

abbrev piece (P : Ideals S) (M : SheafOfModules.{0} R) (n : ℕ) :=
  TraceIdeal.cut u d (power D P n) M

abbrev π (P : Ideals S) (M : SheafOfModules.{0} R) (n : ℕ) : M ⟶ piece u d P M n :=
  out u d (power D P n) M

abbrev transition (M : SheafOfModules.{0} R) (l : Local P) (e : n ≤ m) :
    piece u d P M m ⟶ piece u d P M n :=
  change u d (𝟙 M) (l.pow D n) (power_le D P e)

@[reassoc]
theorem project (M : SheafOfModules.{0} R) (l : Local P) (e : n ≤ m) :
    π u d P M m ≫ transition u d M l e = π u d P M n :=
  (comm u d (𝟙 M) (l.pow D n) (power_le D P e)).trans (Category.id_comp _)

abbrev level (P : Ideals S) (M : SheafOfModules.{0} R) (n : ℕ) :=
  H u.σ p (piece u d P M n) q

abbrev send (P : Ideals S) (M : SheafOfModules.{0} R) (n : ℕ) :
    H u.σ p M q →ₗ[StalkRing.stalk S p] level u q p d P M n :=
  induced u.σ p q (π u d P M n)

abbrev down (M : SheafOfModules.{0} R) (l : Local P) (e : n ≤ m) :
    level u q p d P M m →ₗ[StalkRing.stalk S p] level u q p d P M n :=
  induced u.σ p q (transition u d M l e)

theorem send_down (l : Local P) (e : n ≤ m) (x : H u.σ p M q) :
    down u q p d M l e (send u q p d P M m x) = send u q p d P M n x := by
  unfold down send
  rw [← induced_comp,project]

theorem trans (M : SheafOfModules.{0} R) (l : Local P) (h : i ≤ j) (e : j ≤ m) :
    transition u d M l e ≫ transition u d M l h = transition u d M l (h.trans e) := by
  rw [← cancel_epi (π u d P M m),project_assoc,project,project]
end Oka.Grauert.TraceTower
