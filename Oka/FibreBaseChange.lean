module

public import Oka.ClosedFibre
public import Oka.StalkBaseDimension

/-! Base change with values in the cohomology of the inverse image on the actual closed fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.OnFibre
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
open Cartan Serre Parameter
variable (a : Atlas A) (b : Atlas B) (hp : ZeroOnlyAt D z p)
variable (c : ℂ →+* Coeff S ⊤) (h : Regular u M z)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable [T2Space X]
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable [T1Space Y]
open ComplexStalk


abbrev scalar (p : Y) := scalarModule f p ((pull u.σ ⊤).comp c) (fibre u M z) q

def changeMap :
    let _ := scalar u M z q c p
    Reduction D c (Parameter.image u M q) p z →ₗ[ℂ] (restrict f p (fibre u M z)).H q := by
  let _ := scalar u M z q c p
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  exact (excision (over z u a hp M) ((pull u.σ ⊤).comp c) q).toLinearMap.comp
    (stalkMap u M z q a b hp c)

def obstructionMap :
    let _ := scalar u M z q c p
    (restrict f p (fibre u M z)).H q →ₗ[ℂ] Killed D c (Parameter.image u M (q+1)) p z := by
  let _ := scalar u M z q c p
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  exact (stalkObstruction u M z q a b hp c h).comp
    (excision (over z u a hp M) ((pull u.σ ⊤).comp c) q).symm.toLinearMap

theorem shortExact :
    let _ := scalar u M z q c p
    ShortLinear (changeMap u M z q a b hp c) (obstructionMap u M z q a b hp c h) := by
  let _ := scalar u M z q c p
  let _ := complexModule ((pull u.σ ⊤).comp c) (fibre u M z) q
  exact (stalk_exact u M z q a b hp c h).transport
    (excision (over z u a hp M) ((pull u.σ ⊤).comp c) q)

include h in
theorem iff_injective :
    let _ := scalar u M z q c p
    Function.Bijective (changeMap u M z q a b hp c) ↔
      Function.Injective (scale D c (Parameter.image u M (q+1)) p z) := by
  let _ := scalar u M z q c p
  exact (shortExact u M z q a b hp c h).bijective_iff.trans
    (Submodule.subsingleton_iff_eq_bot.trans LinearMap.ker_eq_bot)

end Oka.Grauert.OnFibre
