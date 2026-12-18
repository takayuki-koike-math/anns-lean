module

public import Oka.FormalFibreFunctions

/-! The same natural change maps used for the inverse limit fit into short exact sequences under regularity. -/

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


variable (h : Regular u M z)

def stalkBoundary (n : ℕ) :
    G c (Parameter.image u (fibre u M (z^n)) q) p →ₗ[ℂ]
      Killed D c (Parameter.image u M (q+1)) p (z^n) :=
  (kernelEquiv c p (times D (Parameter.image u M (q+1)) (z^n))).toLinearMap.comp
    (morph c p (obstruction u M (z^n) q (regular_power u M z h n)))

omit [T2Space X] [T1Space Y] in
theorem stalk_short (n : ℕ) :
    ShortLinear (adicMap u M z q c p n) (stalkBoundary u M z q c p h n) :=
  (ComplexStalk.short c p (Parameter.shortExact u M (z^n) q (regular_power u M z h n))).ends
    (quotientEquiv c p (times D (Parameter.image u M q) (z^n)))
    (kernelEquiv c p (times D (Parameter.image u M (q+1)) (z^n)))

def obstructionAt (n : ℕ) :
    ↥(level u M z q c p n) →ₗ[ℂ] Killed D c (Parameter.image u M (q+1)) p (z^n) :=
  (stalkBoundary u M z q c p h n).comp (atLevel u M z q c p a hp n).symm.toLinearMap

theorem exact_level (n : ℕ) :
    ShortLinear (change u M z q c p a hp n) (obstructionAt u M z q c p a hp h n) :=
  (stalk_short u M z q c p h n).transport (atLevel u M z q c p a hp n)

include h in
theorem criterion (n : ℕ) :
    Function.Bijective (change u M z q c p a hp n) ↔
      Function.Injective (scale D c (Parameter.image u M (q+1)) p (z^n)) :=
  (exact_level u M z q c p a hp h n).bijective_iff.trans
    (Submodule.subsingleton_iff_eq_bot.trans LinearMap.ker_eq_bot)

end Oka.Grauert.FormalFibre
