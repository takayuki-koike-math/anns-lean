module

public import Oka.TraceFormalSquare
public import Oka.LocalFormalFunctions

/-! Formal functions for the cohomology of the inverse image along a fibre, for arbitrary local ideals and proper support. -/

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

include c a b hf hM

/-- The canonical comparison is bijective. No flatness or dimension condition on the fibre. -/
theorem formal_functions :
    Function.Bijective (TraceTower.comparison u q p d M l) := by
  obtain ⟨W,w⟩ := TraceChart.exists_chart l p
  exact (criterion u q c p d l w hf).mpr
    (LocalAdic.formal_functions u M q c p W a b hf hM)

def equiv : completion u q p M P ≃ₗ[StalkRing.stalk S p] threads u q p d M l :=
  LinearEquiv.ofBijective _ (formal_functions u q c p d a b hf hM l)

theorem equiv_apply (x : completion u q p M P) :
    equiv u q c p d a b hf hM l x = TraceTower.comparison u q p d M l x := rfl

theorem equiv_jet (n : ℕ) (x : completion u q p M P) :
    ev u q p d M l n (equiv u q c p d a b hf hM l x) =
      TraceTower.compare u q p d M l n (jet u q p M P n x) := rfl

theorem equiv_of (x : H u.σ p M q) :
    equiv u q c p d a b hf hM l (TraceTower.of u q p M P x) = into u q p d M l x :=
  comparison_of u q p d M l x

theorem value (n : ℕ) (x : H u.σ p M q) :
    ev u q p d M l n (equiv u q c p d a b hf hM l (TraceTower.of u q p M P x)) =
      rightMap f p (TraceTower.π u d P M n) q x := by
  rw [equiv_of,ev_into]
end Oka.Grauert.TraceFormal
