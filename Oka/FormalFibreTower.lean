module

public import Oka.NaturalClosedFibre
public import Oka.PrincipalFormalFunctions
public import Oka.TowerComparison

/-! The inverse system of cohomology groups of infinitesimal fibres, including its natural transition maps. -/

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


/-- The n-th term is ordinary cohomology on the fixed topological fibre,
with the inverse image of the n-th infinitesimal quotient. -/
def level (n : ℕ) : ModuleCat ℂ :=
  let _ := scalarModule f p ((pull u.σ ⊤).comp c) (fibre u M (z^n)) q
  ModuleCat.of ℂ ((restrict f p (fibre u M (z^n))).H q)

/-- The transition is induced by the quotient map, independently of
any isomorphisms with derived stalks. -/
def restrictions : Tower.Transitions (fun n => ↥(level u M z q c p n)) :=
  fun k n => Canonical.onMap (p := p)
    (reduce T (𝟙 M) (pull_factor u (pow_add z k n))) u.σ q c

omit [T2Space X] [T1Space Y] in
theorem restrictions_apply (k n : ℕ) (x : level u M z q c p (k+n)) :
    restrictions u M z q c p k n x =
      Sheaf.H.map ((TopCat.Sheaf.pullback AddCommGrpCat.{0} (inclusion f p)).map
        ((SheafOfModules.toSheaf R).map
          (reduce T (𝟙 M) (pull_factor u (pow_add z k n))))) q x := rfl

def atLevel (n : ℕ) :
    G c (Parameter.image u (fibre u M (z^n)) q) p ≃ₗ[ℂ] ↥(level u M z q c p n) :=
  Canonical.onFibre u.σ (over _ u a (hp.power n) M) q c

theorem compatible_level (k n : ℕ)
    (x : G c (Parameter.image u (fibre u M (z^(k+n))) q) p) :
    restrictions u M z q c p k n (atLevel u M z q c p a hp (k+n) x) =
      atLevel u M z q c p a hp n (images u M z q c p k n x) :=
  (Canonical.natural (reduce T (𝟙 M) (pull_factor u (pow_add z k n))) u.σ
    (over _ u a (hp.power (k+n)) M) (over _ u a (hp.power n) M) q c x).symm

abbrev sections := ↥(Tower.limit (restrictions u M z q c p))

def compare : formalImages u M z q c p ≃ₗ[ℂ] sections u M z q c p :=
  Tower.liftEquiv (atLevel u M z q c p a hp) (compatible_level u M z q c p a hp)

end Oka.Grauert.FormalFibre
