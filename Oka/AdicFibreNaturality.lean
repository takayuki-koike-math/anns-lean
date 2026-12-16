module

public import Oka.AdicClosedFibre
public import Oka.AdicNatural

/-! Naturality of formal functions on the fibre for all powers of a finitely generated ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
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
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (l : List (Coeff S ⊤))
open OnFibre
variable [T2Space X] [T1Space Y]
variable (a : Atlas A) (hp : Only D l p)


def levelMap (n : ℕ) : ↥(onLevel u M q c p l n) →ₗ[ℂ] ↥(onLevel u N q c p l n) :=
  Canonical.onMap (p := p) (termMap u w l n) u.σ q c

omit [T2Space X] [T1Space Y] in
theorem levelMap_apply (n : ℕ) (x : onLevel u M q c p l n) :
    levelMap u w q c p l n x =
      Sheaf.H.map ((TopCat.Sheaf.pullback AddCommGrpCat.{0} (inclusion f p)).map
        ((SheafOfModules.toSheaf R).map (termMap u w l n))) q x := rfl

omit [T2Space X] [T1Space Y] in
theorem levelMap_commutes (k n : ℕ) (x : onLevel u M q c p l (k+n)) :
    restrictions u N q c p l k n (levelMap u w q c p l (k+n) x) =
      levelMap u w q c p l n (restrictions u M q c p l k n x) := by
  rw [restrictions_apply,levelMap_apply,levelMap_apply,restrictions_apply,
    ← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply,
    ← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,
    termMap_down u w l k n]

def bySections : sections u M q c p l →ₗ[ℂ] sections u N q c p l :=
  Tower.map (levelMap u w q c p l) (levelMap_commutes u w q c p l)

theorem fibre_natural (n : ℕ) (x : E u q c p (Q u M (mixed l n))) :
    fibreEquiv u N q c p l a hp n (pushMap u q c p (termMap u w l n) x) =
      levelMap u w q c p l n (fibreEquiv u M q c p l a hp n x) :=
  Canonical.natural (termMap u w l n) u.σ (overPoint u M p l a hp n)
    (overPoint u N p l a hp n) q c x

theorem change_natural (n : ℕ) (x : residue D c p (Parameter.image u M q) (mixed l n)) :
    change u N q c p l a hp n (byQuotients u w q c p l n x) =
      levelMap u w q c p l n (change u M q c p l a hp n x) := by
  simp only [change,LinearMap.comp_apply,LinearEquiv.coe_coe,natural_compare]
  exact fibre_natural u w q c p l a hp n _

theorem onFibre_natural (x : completed D c p (Parameter.image u M q) l) :
    onFibre u N q c p l a hp (byCompletion u w q c p l x) =
      bySections u w q c p l (onFibre u M q c p l a hp x) :=
  Subtype.ext (funext fun n => change_natural u w q c p l a hp n (x.val n))

end Oka.Grauert.Adic
