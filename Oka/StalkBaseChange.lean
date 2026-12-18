module

public import Oka.StalkParameter
public import Oka.ParameterLinear

/-! Base change on the actual stalk modulo the parameter, with values in ordinary sheaf cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Parameter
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
variable (M) (z : Coeff S ⊤) (q : ℕ)
open Cartan Serre
variable [T1Space Y] (a : Atlas A) (b : Atlas B) (hp : ZeroOnlyAt D z p)
variable (c : ℂ →+* Coeff S ⊤) (h : Regular u M z)
open ComplexStalk


def stalkMap :
    let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
    Reduction D c (image u M q) p z →ₗ[ℂ] (under (fibre u M z)).H q := by
  let _ := sectionsModule c (leftTerm u M z q)
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  exact (baseChange u M z q a hp c).comp
    (quotientSections c p _ (at_mod z b hp (image u M q))).toLinearMap

def stalkObstruction :
    let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
    (under (fibre u M z)).H q →ₗ[ℂ] Killed D c (image u M (q+1)) p z := by
  let _ := sectionsModule c (rightTerm u M z q)
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  exact (kernelSections c p _ (at_ann z b hp (image u M (q+1)))).toLinearMap.comp
    (boundary u M z q a hp c h)

theorem stalk_exact :
    let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
    ShortLinear (stalkMap u M z q a b hp c) (stalkObstruction u M z q a b hp c h) := by
  let _ := sectionsModule c (leftTerm u M z q)
  let _ := sectionsModule c (rightTerm u M z q)
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  exact (exact_linear u M z q a b hp c h).ends
    (quotientSections c p _ (at_mod z b hp (image u M q)))
    (kernelSections c p _ (at_ann z b hp (image u M (q+1))))

include h in
theorem stalk_iff :
    let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
    Function.Bijective (stalkMap u M z q a b hp c) ↔
      Function.Injective (scale D c (image u M (q+1)) p z) := by
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  exact (stalk_exact u M z q a b hp c h).bijective_iff.trans
    (Submodule.subsingleton_iff_eq_bot.trans LinearMap.ker_eq_bot)

end Oka.Grauert.Parameter
