module

public import Oka.NormalizeIntermediateDescent
public import Oka.NormalizeConductorStalk

/-! Conductors and descent for the direct-image ring of any modification. -/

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
variable (h : IsModification u)

abbrev directConductor (u : Grauert.Map B A j) (p : X) : Ideal (baseStalk A p) :=
  Conductor.lower (baseStalk A p) (directStalk u p)

namespace IsModification
include h

theorem conductor_le (p : X) : conductorIdeal A p ≤ directConductor u p :=
  Conductor.lower_anti (h.inclusion p) (h.inclusion_injective p)

theorem conductor_eq (n : Normal B) (p : X) : conductorIdeal A p = directConductor u p :=
  Conductor.lower_congr (h.imageAlgebraEquiv n p)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem conductor_top : directConductor u p = ⊤ ↔ DescendsAt u p := by
  rw [descendsAt_iff h.proper.isClosedMap,direct_surjective]
  exact Conductor.lower_top _ _

def directSquare (p : X) :
    baseStalk A p ≃+* Conductor.compatible (baseStalk A p) (directStalk u p) :=
  Conductor.square _ _ (direct_injective u h.onto p)

omit h [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem conductor_anti {W : Type} [TopologicalSpace W] {C : Functions W}
    {l : TopCat.of W ⟶ TopCat.of Y} (v : Grauert.Map C B l) (e : Function.Surjective l)
    (p : X) : directConductor (v.comp u) p ≤ directConductor u p :=
  Conductor.lower_anti (changeSource u v p) (changeSource_injective u v e p)

end IsModification
end Oka.Grauert.Normalize
