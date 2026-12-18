module

public import Oka.FormalFibreFunctions
public import Oka.FormalQuotientMap

/-! The formal comparison commutes with morphisms of the original modules, at finite level and in the inverse limit. -/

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
variable (w : M ⟶ N) (z : Coeff S ⊤) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open OnFibre
variable [T2Space X] [T1Space Y]
variable (a : Atlas A) (hp : ZeroOnlyAt D z p)


def levelMap (n : ℕ) : ↥(level u M z q c p n) →ₗ[ℂ] ↥(level u N z q c p n) :=
  Canonical.onMap (p := p) (onQuotient u w z n) u.σ q c

omit [T2Space X] [T1Space Y] in
theorem levelMap_apply (n : ℕ) (x : level u M z q c p n) :
    levelMap u w z q c p n x =
      Sheaf.H.map ((TopCat.Sheaf.pullback AddCommGrpCat.{0} (inclusion f p)).map
        ((SheafOfModules.toSheaf R).map (onQuotient u w z n))) q x := rfl

omit [T2Space X] [T1Space Y] in
theorem levelMap_commutes (k n : ℕ) (x : level u M z q c p (k+n)) :
    restrictions u N z q c p k n (levelMap u w z q c p (k+n) x) =
      levelMap u w z q c p n (restrictions u M z q c p k n x) := by
  rw [restrictions_apply,levelMap_apply,levelMap_apply,restrictions_apply,
    ← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply,
    ← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,
    commute_quotient]

def onSections : sections u M z q c p →ₗ[ℂ] sections u N z q c p :=
  Tower.map (levelMap u w z q c p) (levelMap_commutes u w z q c p)

theorem natural_atLevel (n : ℕ) (x : G c (Parameter.image u (fibre u M (z^n)) q) p) :
    atLevel u N z q c p a hp n
        (morph c p (((direct u.σ).rightDerived q).map (onQuotient u w z n)) x) =
      levelMap u w z q c p n (atLevel u M z q c p a hp n x) :=
  Canonical.natural (onQuotient u w z n) u.σ
    (over _ u a (hp.power n) M) (over _ u a (hp.power n) N) q c x

theorem natural_change (n : ℕ) (x : Reduction D c (Parameter.image u M q) p (z^n)) :
    change u N z q c p a hp n (quotientMap u w z q c p n x) =
      levelMap u w z q c p n (change u M z q c p a hp n x) := by
  simp only [change,LinearMap.comp_apply,LinearEquiv.coe_coe,adic_natural]
  exact natural_atLevel u w z q c p a hp n (adicMap u M z q c p n x)

theorem natural (x : completion D c (Parameter.image u M q) p z) :
    formal u N z q c p a hp (onCompletion u w z q c p x) =
      onSections u w z q c p (formal u M z q c p a hp x) := by
  refine Subtype.ext (funext fun n => ?_)
  exact natural_change u w z q c p a hp n (x.val n)

end Oka.Grauert.FormalFibre
