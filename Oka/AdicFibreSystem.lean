module

public import Oka.AdicFormalFunctions
public import Oka.NaturalClosedFibre

/-! The inverse system of ordinary cohomology on a common zero fibre, for the full powers of a finitely generated ideal. -/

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
variable {z w t : Coeff S ⊤}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (l : List (Coeff S ⊤))
open OnFibre


def Vanishes (D : Thickening S B) (l : List (Coeff S ⊤)) (p : Y) : Prop :=
  ∀ z ∈ l, Parameter.value D z p = 0

def Only (D : Thickening S B) (l : List (Coeff S ⊤)) (p : Y) : Prop :=
  ∀ y, Vanishes D l y → y = p

theorem overPoint (a : Atlas A) (hp : Only D l p) (n : ℕ) :
    Serre.OverPoint f p (Q u M (mixed l n)) := by
  intro x hx
  apply hp
  intro z hz
  have he := cut_killed T M (List.mem_map_of_mem (f := pull u.σ ⊤) (pow_mem hz n))
  have e := killed_off a he x hx
  rw [value_pull] at e
  change B.ev ⟨f x,show f x ∈ (⊤ : Opens Y) from trivial⟩ (D.map ⊤ (z^n)) = 0 at e
  rw [map_pow,map_pow] at e
  exact eq_zero_of_pow_eq_zero e

/-- The n-th quotient is formed before taking the inverse image on the
underlying topological fibre. -/
def onLevel (n : ℕ) : ModuleCat ℂ :=
  let _ := scalarModule f p ((pull u.σ ⊤).comp c) (Q u M (mixed l n)) q
  ModuleCat.of ℂ ((restrict f p (Q u M (mixed l n))).H q)

def restrictions : Tower.Transitions (fun n => ↥(onLevel u M q c p l n)) :=
  fun k n => Canonical.onMap (p := p)
    (arrow u (𝟙 M) (mixed_le l (Nat.le_add_left n k))) u.σ q c

theorem restrictions_apply (k n : ℕ) (x : onLevel u M q c p l (k+n)) :
    restrictions u M q c p l k n x =
      Sheaf.H.map ((TopCat.Sheaf.pullback AddCommGrpCat.{0} (inclusion f p)).map
        ((SheafOfModules.toSheaf R).map
          (arrow u (𝟙 M) (mixed_le l (Nat.le_add_left n k))))) q x := rfl

variable [T2Space X] [T1Space Y]
variable (a : Atlas A) (hp : Only D l p)

def fibreEquiv (n : ℕ) :
    E u q c p (Q u M (mixed l n)) ≃ₗ[ℂ] ↥(onLevel u M q c p l n) :=
  Canonical.onFibre u.σ (overPoint u M p l a hp n) q c

theorem commutes (k n : ℕ) (x : E u q c p (Q u M (mixed l (k+n)))) :
    restrictions u M q c p l k n (fibreEquiv u M q c p l a hp (k+n) x) =
      fibreEquiv u M q c p l a hp n ((images u M q c p l).arrows k n x) :=
  (Canonical.natural (arrow u (𝟙 M) (mixed_le l (Nat.le_add_left n k))) u.σ
    (overPoint u M p l a hp (k+n)) (overPoint u M p l a hp n) q c x).symm

end Oka.Grauert.Adic
