module

public import Oka.LerayExceptional

/-! For a proper map to a Stein space, finiteness in every positive degree is equivalent to finiteness in degree one, and to finiteness of the set of infinite fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Remmert SupportedFibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E K : Set X} {L : Set Y} {I : Type}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M : SheafOfModules.{0} R}

def FinitePositive (c : ℂ →+* Coeff R ⊤) : Prop :=
  ∀ q : ℕ, 0 < q → FiniteOn c univ q

def DiscreteFinite (a : Atlas A) : Prop :=
  ∀ E : Set X, IsClosed E → _root_.IsDiscrete E → FiniteH a.scalars (A.vanishingIdeal E) 1

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (H : IsStein B)
variable (hz : AnalyticSubset A Z) (hf : IsProperMap (fun x : Z => f x.val))
variable {T : Thickening R A} {D : Thickening S B}
variable (u : Layers.Lift T D g) (c : ℂ →+* Coeff S ⊤) (hc : (D.map ⊤).comp c = b.scalars)

include a in
theorem discrete_of_first (T : Thickening R A) (r : ℂ →+* Coeff R ⊤)
    (hr : (T.map ⊤).comp r = a.scalars) (h : FiniteOn r univ 1) :
    DiscreteFinite a := by
  intro E he d
  apply (finiteH_forget T a r hr _ _).mp
  exact h _ (subset_univ _) (Layers.restriction T
    (a.ideal_coherent (a.analytic_discrete he (Convexity.isolated d))))

variable (h : IsProperMap f)
include a b g H h

theorem finite_of_discrete (e : DiscreteFinite a) : {p | (Fiber f p).Infinite}.Finite := by
  by_contra hi
  obtain ⟨E,he,d,hn⟩ := infinite_ideal a b g H h hi
  exact hn (e E he d)

include u hc

theorem finite_of_exceptional (he : {p | (Fiber f p).Infinite}.Finite) :
    FinitePositive ((pull u.σ ⊤).comp c) := by
  intro q hq N _ hN
  have hp := properSupport_of_proper h N
  apply (finite_iff q u a b H hp hN c hc).mpr
  apply he.subset
  intro p hv hfin
  exact SupportedFibres.vanishing u N p a b hp (hfin.subset inter_subset_right)
    q hq N Subset.rfl hN hv

theorem finite_criterion :
    FinitePositive ((pull u.σ ⊤).comp c) ↔ {p | (Fiber f p).Infinite}.Finite :=
  ⟨fun e => finite_of_discrete a b g H h
    (discrete_of_first a T _ (pull_constants b g u c hc a) (e 1 Nat.one_pos)),
    finite_of_exceptional a b g H u c hc h⟩

theorem first_criterion :
    FiniteOn ((pull u.σ ⊤).comp c) univ 1 ↔ {p | (Fiber f p).Infinite}.Finite :=
  ⟨fun e => finite_of_discrete a b g H h
    (discrete_of_first a T _ (pull_constants b g u c hc a) e),
    fun e => finite_of_exceptional a b g H u c hc h e 1 Nat.one_pos⟩
end Oka.Grauert.Leray
