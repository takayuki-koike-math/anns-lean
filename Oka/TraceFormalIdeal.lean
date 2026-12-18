module

public import Oka.TraceFormalNatural

/-! The ideal of completion can be given by its value in the local ring. -/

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

variable {I : Ideal (StalkRing.stalk S p)}

def byIdeal (h : P p = I) :
    let _ := StalkRing.ring D p
    AdicCompletion I (H u.σ p M q) ≃ₗ[StalkRing.stalk S p] threads u q p d M l := by
  subst I
  exact equiv u q c p d a b hf hM l

theorem byIdeal_of (h : P p = I) (x : H u.σ p M q) :
    let _ := StalkRing.ring D p
    byIdeal u q c p d a b hf hM l h (AdicCompletion.of I (H u.σ p M q) x) =
      into u q p d M l x := by
  subst I
  exact equiv_of u q c p d a b hf hM l x
end Oka.Grauert.TraceFormal
