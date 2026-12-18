module

public import Oka.TraceFormalIdeal

/-! Completion at the maximal ideal compared with all infinitesimal neighbourhoods of the given fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceFormal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower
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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)

abbrev pointIdeal (D : Thickening S B) (p : Y) := Components.along D ({p} : Set Y)

omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem point_local (D : Thickening S B) (b : Atlas B) (p : Y) :
    Local (pointIdeal D p) :=
  IdealFamily.analytic D b (b.analytic_finite (Set.finite_singleton p))

abbrev pointSystem (M : SheafOfModules.{0} R) :=
  threads u q p d M (point_local D b p)

def point :
    let _ := StalkRing.ring D p
    AdicCompletion (StalkRing.maximal D p) (H u.σ p M q) ≃ₗ[StalkRing.stalk S p]
      pointSystem u q p d b M :=
  byIdeal u q c p d a b hf hM (point_local D b p) (along_point p D)

theorem point_of (n : ℕ) (x : H u.σ p M q) :
    let _ := StalkRing.ring D p
    ev u q p d M (point_local D b p) n
        (point u q c p d a b hf hM (AdicCompletion.of (StalkRing.maximal D p) (H u.σ p M q) x)) =
      rightMap f p (TraceTower.π u d (pointIdeal D p) M n) q x := by
  intro _
  unfold point
  rw [byIdeal_of,ev_into]

include c a b hf hM in
theorem germ_ext (x y : H u.σ p M q) :
    x = y ↔ ∀ n, send u q p d (pointIdeal D p) M n x = send u q p d (pointIdeal D p) M n y := by
  have k : pointIdeal D p p ≠ ⊤ := by
    rw [pointIdeal,along_point]
    exact StalkModule.maximal_ne_top p D b
  exact detects u q c p d a b hf hM (point_local D b p) k x y
end Oka.Grauert.TraceFormal
