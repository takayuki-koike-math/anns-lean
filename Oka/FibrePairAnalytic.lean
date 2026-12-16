module

public import Oka.FibrePairEquations
public import Oka.AnalyticDifference
public import Oka.SupportFiniteLocus

/-! The relation defined by equality of all local direct-image functions is analytic. Its off-diagonal closure is analytic too. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibrePairs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Remmert Fibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E : Set X} {p : Y} {x y : X} {U W : Opens X} {V D : Opens Y}
variable {I : Type} [Fintype I]
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f)
variable (hz : AnalyticSubset A Z) (hf : IsProperMap (fun x : Z => f x.val))


open Cartesian

def residual (A : Functions X) (f : TopCat.of X ⟶ TopCat.of Y) (Z : Set X) :=
  closure (pairs A f Z \ Set.diagonal X)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] in
include a b g hz in
theorem analytic_of_finite (ht : (push g.ringMap (QuotientSheaf A Z)).IsFiniteType) :
    AnalyticSubset (product a a) (pairs A f Z) := by
  apply analytic_iff_equations.mpr
  intro z
  have hs := analytic_same a b g hz
  by_cases h : z ∈ same f Z
  · obtain ⟨E,hE,e⟩ := equations a g ht z h.2
    apply ((analytic_iff_equations.mp hs z).inter hE).congr
    filter_upwards [e] with w hw
    exact and_congr_right hw
  · apply (EquationsAt.empty (product a a) z).congr
    filter_upwards [hs.closed.isOpen_compl.mem_nhds h] with w hw
    exact iff_of_false id (fun k => hw k.1)

include a b g hz hf

theorem generators : (push g.ringMap (QuotientSheaf A Z)).IsFiniteType := by
  have h := proper_on_support g a b (support_proper A hz.closed hf) (quotient_coherent a hz) 0
  exact (coherent_via_iso (zeroth g.ringMap _).symm h).1

theorem analytic : AnalyticSubset (product a a) (pairs A f Z) :=
  analytic_of_finite a b g hz (generators a b g hz hf)

theorem analytic_residual : AnalyticSubset (product a a) (residual A f Z) :=
  SupportedFibres.analytic_difference (atlas a a) (analytic a b g hz hf)
    (Cartesian.diagonal a)

theorem residual_le : residual A f Z ⊆ pairs A f Z :=
  closure_minimal sdiff_subset (analytic a b g hz hf).closed
end Oka.Grauert.FibrePairs
