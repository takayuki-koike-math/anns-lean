module

public import Oka.AdicIndependence

/-! Independence under a change of generators on ordinary cohomology of every infinitesimal neighbourhood. -/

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
variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (I : Ideal (Coeff S ⊤)) (hi : ideal l = I)


variable (hp : Isolated D I p)

include hi hp in
omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem only_of_presentation : Only D l p := by
  intro y hy
  apply hp
  rw [← hi]
  exact (vanishes_ideal D y).mp hy

def presentedFibreEquiv :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p (Parameter.image u M q)
    let _ := scalarTower D c p (Parameter.image u M q)
    AdicCompletion I (E u q c p M) ≃ₗ[ℂ] sections u M q c p l :=
  let _ := ring D
  let _ := Module.compHom (Coeff S ⊤) c
  let _ := scalars D c p (Parameter.image u M q)
  let _ := scalarTower D c p (Parameter.image u M q)
  (presentedEquiv u M q c p l a b hf hM I hi).trans
    (levelEquiv u M q c p l a (only_of_presentation p l I hi hp))

theorem fibre_independent {m : List (Coeff S ⊤)} (hm : ideal m = I) (n : ℕ) :
    let _ := ring D
    let _ := Module.compHom (Coeff S ⊤) c
    let _ := scalars D c p (Parameter.image u M q)
    let _ := scalarTower D c p (Parameter.image u M q)
    ∀ x : AdicCompletion I (E u q c p M),
      Canonical.onMap (p := p) (presentation u M (same_power l D (hi.trans hm.symm) n)).hom u.σ q c
        ((presentedFibreEquiv u M q c p l a b hf hM I hi hp x).val n) =
        (presentedFibreEquiv u M q c p m a b hf hM I hm hp x).val n := by
  let _ := ring D
  let _ := Module.compHom (Coeff S ⊤) c
  let _ := scalars D c p (Parameter.image u M q)
  let _ := scalarTower D c p (Parameter.image u M q)
  dsimp only
  intro x
  let h := only_of_presentation p l I hi hp
  let k := only_of_presentation p m I hm hp
  let v := (presentation u M (same_power l D (hi.trans hm.symm) n)).hom
  change Canonical.onMap (p := p) v u.σ q c (fibreEquiv u M q c p l a h n
    ((presentedEquiv u M q c p l a b hf hM I hi x).val n)) =
    fibreEquiv u M q c p m a k n ((presentedEquiv u M q c p m a b hf hM I hm x).val n)
  rw [← independent u M q c p l a b hf hM I hi hm n x]
  exact (Canonical.natural v u.σ (overPoint u M p l a h n)
    (overPoint u M p m a k n) q c _).symm
end Oka.Grauert.Adic
