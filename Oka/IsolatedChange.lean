module

public import Oka.IsolatedLevel

/-! Canonical recharting at every order. The identifications satisfy the identity and cocycle laws. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Isolated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W' : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X]
variable [T2Space Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)

variable {J : Ideal (stalk S p)} (W V' Z : Equations S p J) (hw : W.closedAt D) (hv : V'.closedAt D) (hz : Z.closedAt D)

def rechart (n : ℕ) :
    ↥(cohomology u M q c p W n) ≃ₗ[ℂ] ↥(cohomology u M q c p V' n) :=
  (level u q c p d a b hf W hw n).trans (level u q c p d a b hf V' hv n).symm

theorem apply_rechart (n : ℕ) (x : ↥(cohomology u M q c p W n)) :
    level u q c p d a b hf V' hv n (rechart u q c p d a b hf W V' hw hv n x) =
      level u q c p d a b hf W hw n x :=
  LinearEquiv.apply_symm_apply _ _

theorem rechart_self (n : ℕ) (x : ↥(cohomology u M q c p W n)) :
    rechart u q c p d a b hf W W hw hw n x = x :=
  LinearEquiv.symm_apply_apply _ _

theorem cocycle (n : ℕ) (x : ↥(cohomology u M q c p W n)) :
    rechart u q c p d a b hf V' Z hv hz n (rechart u q c p d a b hf W V' hw hv n x) =
      rechart u q c p d a b hf W Z hw hz n x := by
  apply (level u q c p d a b hf Z hz n).injective
  rw [apply_rechart,apply_rechart,apply_rechart]

theorem change (n : ℕ) (x : jet u M q c p J n) :
    rechart u q c p d a b hf W V' hw hv n (LocalAdic.change u M q c p W a hw n x) =
      LocalAdic.change u M q c p V' a hv n x := by
  apply (level u q c p d a b hf V' hv n).injective
  rw [apply_rechart,level_change,level_change]

theorem down (i n : ℕ) (x : ↥(cohomology u M q c p W (i+n))) :
    rechart u q c p d a b hf W V' hw hv n (LocalAdic.transition u M q c p W i n x) =
      LocalAdic.transition u M q c p V' i n (rechart u q c p d a b hf W V' hw hv (i+n) x) := by
  apply (level u q c p d a b hf V' hv n).injective
  rw [apply_rechart,level_down,level_down,apply_rechart]
end Oka.Grauert.Isolated
