module

public import Oka.NormalizeConductorCoherence
public import Oka.AnnihilatorSupport
public import Oka.NormalizeDescentLocus

/-! The conductor of a proper holomorphic map is coherent. Its zero locus detects failure of holomorphic descent. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

variable (u : Grauert.Map B A j) (a : Atlas A) (b : Atlas B) (k : IsProperMap j)

abbrev directConductorSheaf (a : Atlas A) (u : Grauert.Map B A j) :
    (SheafOfModules.unit A.R).Submodule :=
  IdealFamily.idealSheaf a.scalars (directConductor u)

include a b k

theorem direct_local : IdealFamily.Local (directConductor u) := by
  rw [show directConductor u = StalkAnnihilator.atPoint a.scalars (cokernel (pullUnit u))
    from funext (direct_annihilator u a.scalars)]
  exact StalkAnnihilator.equations A.trivialThickening a.scalars (descent_cokernel a b k u)

theorem direct_conductor_coherent :
    Coherent A.R (directConductorSheaf a u).toSheafOfModules :=
  ((direct_local u a b k).prescription a.scalars).coherent a.scalars a.coherent

theorem direct_conductor_failure :
    {p | directConductor u p ≠ ⊤} = descentFailure u := by
  rw [show directConductor u = StalkAnnihilator.atPoint a.scalars (cokernel (pullUnit u))
    from funext (direct_annihilator u a.scalars)]
  exact (StalkAnnihilator.support a.scalars (descent_cokernel a b k u).1).trans
    (failure_support a b k u)
end Oka.Grauert.Normalize
