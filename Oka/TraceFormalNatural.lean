module

public import Oka.TraceFormalApproximation

/-! Naturality in coefficients and in the ideal, and independence of the choice of auxiliary scalars on the base. -/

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

variable (hn : ProperSupport f N) (hN : Coherent R N)

theorem natural (v : M ⟶ N) (k : Local Q) (e : P ≤ Q) (x : completion u q p M P) :
    TraceTower.map u q p d v l k e (equiv u q c p d a b hf hM l x) =
      equiv u q c p d a b hn hN k (completed u q p v e x) :=
  comparison_natural u q p d v e l k x

theorem natural_symm (v : M ⟶ N) (k : Local Q) (e : P ≤ Q) (x : threads u q p d M l) :
    completed u q p v e ((equiv u q c p d a b hf hM l).symm x) =
      (equiv u q c p d a b hn hN k).symm (TraceTower.map u q p d v l k e x) := by
  apply (equiv u q c p d a b hn hN k).injective
  rw [← natural u q c p d a b hf hM l hn hN v k e,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem independent (c' : ℂ →+* Coeff S ⊤) :
    equiv u q c p d a b hf hM l = equiv u q c' p d a b hf hM l := by
  apply LinearEquiv.ext
  intro x
  rfl
end Oka.Grauert.TraceFormal
