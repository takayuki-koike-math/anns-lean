module

public import Oka.NormalizeDescendsAt
public import Oka.NormalizeDirect

/-! Grauert's theorem makes the failure of descent a closed analytic subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

/-- Locus where the full inverse image carries strictly more germs. -/
def descentFailure (u : Grauert.Map B A j) : Set X := {p | ¬DescendsAt u p}

variable (a : Atlas A) (c : Atlas B) (h : IsProperMap j)

include a c h

theorem proper_structure_coherent (u : Grauert.Map B A j) :
    Coherent A.R (push u.ringMap (SheafOfModules.unit B.R)) :=
  coherent_via_iso (zeroth u.ringMap _).symm (proper_coherent u c a h c.coherent 0)

theorem descent_cokernel (u : Grauert.Map B A j) :
    Coherent A.R (cokernel (pullUnit u)) :=
  cokernel_coherent (pullUnit u) a.coherent.1 (proper_structure_coherent a c h u)

theorem failure_support (u : Grauert.Map B A j) :
    moduleSupport (cokernel (pullUnit u)) = descentFailure u := by
  ext x
  change x ∈ moduleSupport (cokernel (pullUnit u)) ↔ ¬DescendsAt u x
  rw [descendsAt_iff h.isClosedMap,← cokernel_off (pullUnit u)
    (proper_structure_coherent a c h u).1,not_not]

theorem failure_analytic (u : Grauert.Map B A j) : AnalyticSubset A (descentFailure u) := by
  rw [← failure_support a c h u]
  exact support_analytic a (descent_cokernel a c h u)
end Oka.Grauert.Normalize
