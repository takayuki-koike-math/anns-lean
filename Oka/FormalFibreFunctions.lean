module

public import Oka.FormalFibreTower

/-! Formal functions for a parameter supported at one point, as an inverse limit of ordinary cohomology groups on the fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable (M) (z : Coeff S ⊤) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open OnFibre
variable [T2Space X] [T1Space Y]
variable (a : Atlas A) (hp : ZeroOnlyAt D z p)


def change (n : ℕ) :
    Reduction D c (Parameter.image u M q) p (z^n) →ₗ[ℂ] ↥(level u M z q c p n) :=
  (atLevel u M z q c p a hp n).toLinearMap.comp (adicMap u M z q c p n)

theorem change_mk (n : ℕ) (x : G c (Parameter.image u M q) p) :
    change u M z q c p a hp n (Submodule.Quotient.mk x) =
      atLevel u M z q c p a hp n (morph c p (res u M (z^n) q) x) := by
  rw [change,LinearMap.comp_apply,adicMap_mk]
  rfl

theorem change_natural (k n : ℕ) (x : Reduction D c (Parameter.image u M q) p (z^(k+n))) :
    restrictions u M z q c p k n (change u M z q c p a hp (k+n) x) =
      change u M z q c p a hp n (reductions D c (Parameter.image u M q) p z k n x) := by
  simp only [change,LinearMap.comp_apply,LinearEquiv.coe_coe,compatible_level,compatible]

def formal :
    completion D c (Parameter.image u M q) p z →ₗ[ℂ] sections u M z q c p :=
  (compare u M z q c p a hp).toLinearMap.comp (formalMap u M z q c p)

theorem formal_apply (x : completion D c (Parameter.image u M q) p z) (n : ℕ) :
    (formal u M z q c p a hp x).val n = change u M z q c p a hp n (x.val n) :=
  rfl

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)

include a b hp hf hM in
theorem formal_functions : Function.Bijective (formal u M z q c p a hp) :=
  (compare u M z q c p a hp).bijective.comp
    (Principal.formal_functions u M z q c p a b hf hM)

def completionEquiv :
    completion D c (Parameter.image u M q) p z ≃ₗ[ℂ] sections u M z q c p :=
  LinearEquiv.ofBijective (formal u M z q c p a hp)
    (formal_functions u M z q c p a hp b hf hM)

theorem completionEquiv_apply (x : completion D c (Parameter.image u M q) p z) (n : ℕ) :
    (completionEquiv u M z q c p a hp b hf hM x).val n =
      change u M z q c p a hp n (x.val n) :=
  rfl

end Oka.Grauert.FormalFibre
