module

public import Oka.RegularLevel
public import Oka.RegularAlong
public import Oka.RegularLocalFreedom

/-! The comparison with ordinary sheaf cohomology of the quotient on the topological fibre, from the residue of the higher direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {z w : Coeff S ⊤} {l m : List (Coeff S ⊤)}
variable [T2Space X] [T1Space Y]
variable (a : Atlas A) (e : Spans D p l) (hp : Only D l p)

def specialization : LocalRank.space D c (Parameter.image u M q) p →ₗ[ℂ]
    ↥(onLevel u M q c p l 1) :=
  (Adic.change u M q c p l a hp 1).comp (firstEquiv D c p _ e).toLinearMap

theorem specialization_apply (x : E u q c p M) :
    specialization u M q c p a e hp (LocalRank.project D c _ p x) =
      Adic.fibreEquiv u M q c p l a hp 1 (toCut u q c p M (mixed l 1) x) := rfl

theorem specialization_onto :
    Function.Surjective (specialization u M q c p a e hp) ↔
      Function.Surjective (Adic.compare u M q c p l) := by
  refine (Function.Surjective.of_comp_iff (Adic.change u M q c p l a hp 1)
    (firstEquiv D c p _ e).surjective).trans ?_
  refine (Function.Surjective.of_comp_iff' (Adic.fibreEquiv u M q c p l a hp 1).bijective
    (Adic.compare u M q c p (mixed l 1))).trans ?_
  rw [mixed_one]

theorem specialization_bijective :
    Function.Bijective (specialization u M q c p a e hp) ↔
      Function.Bijective (Adic.compare u M q c p l) := by
  refine (Function.Bijective.of_comp_iff (Adic.change u M q c p l a hp 1)
    (firstEquiv D c p _ e).bijective).trans ?_
  refine (Function.Bijective.of_comp_iff' (Adic.fibreEquiv u M q c p l a hp 1).bijective
    (Adic.compare u M q c p (mixed l 1))).trans ?_
  rw [mixed_one]
end Oka.Grauert.RegularSequence
