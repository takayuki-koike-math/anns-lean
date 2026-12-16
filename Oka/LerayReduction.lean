module

public import Oka.LerayFiniteness
public import Oka.ConvexThickening

/-! The intrinsic finiteness criterion using the canonical Remmert reduction. Only the first cohomology of closed discrete ideals needs to be tested. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Oka.Grauert.Convexity
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E K : Set X} {L : Set Y} {I : Type}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M : SheafOfModules.{0} R}

def exceptionalValues (A : Functions X) :=
  {p : Space A | (Fiber (π A) p).Infinite}

def OneConvex (A : Functions X) : Prop :=
  Convex A ∧ (exceptionalValues A).Finite

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)
include a

theorem of_discrete (e : DiscreteFinite a) : OneConvex A := by
  have h := convex_of_finite a e
  have := Convexity.locally_compact h
  have := Convexity.countable h
  exact ⟨h,finite_of_discrete a (Convexity.atlas h a) (Convexity.projection h a) (Convexity.stein h a) (Convexity.proper h) e⟩

theorem all_positive (e : OneConvex A) : FinitePositive a.scalars := by
  obtain ⟨h,d⟩ := e
  have := Convexity.locally_compact h
  have := Convexity.countable h
  let b := Convexity.atlas h a
  let g := Convexity.projection h a
  have he := finite_of_exceptional a b g (Convexity.stein h a) (liftReduced g) b.scalars rfl (Convexity.proper h) d
  change FinitePositive ((pull g.ringMap ⊤).comp b.scalars) at he
  rwa [g.scalars a b] at he

theorem first_discrete (e : FiniteOn a.scalars univ 1) : DiscreteFinite a := by
  intro E he d
  exact e _ (subset_univ _) (a.ideal_coherent (a.analytic_discrete he (isolated d)))

theorem discrete_iff : DiscreteFinite a ↔ OneConvex A :=
  ⟨of_discrete a,fun h => first_discrete a (all_positive a h 1 Nat.one_pos)⟩

theorem first_iff : FiniteOn a.scalars univ 1 ↔ OneConvex A :=
  ⟨fun e => of_discrete a (first_discrete a e),fun e => all_positive a e 1 Nat.one_pos⟩

theorem positive_iff : FinitePositive a.scalars ↔ OneConvex A :=
  ⟨fun h => (Leray.first_iff a).mp (h 1 Nat.one_pos),all_positive a⟩

theorem proper_stein_iff [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (b : Atlas B) (g : Map A B f) (H : IsStein B) (h : IsProperMap f) :
    OneConvex A ↔ {p | (Fiber f p).Infinite}.Finite := by
  have he := finite_criterion a b g H (liftReduced g) b.scalars rfl h
  change FinitePositive ((pull g.ringMap ⊤).comp b.scalars) ↔ _ at he
  rwa [g.scalars a b,positive_iff] at he
end Oka.Grauert.Leray
