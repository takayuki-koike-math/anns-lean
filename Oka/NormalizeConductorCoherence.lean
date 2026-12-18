module

public import Oka.NormalizeDirectAnnihilator
public import Oka.AnnihilatorCoherence

/-! The full conductor sheaf is coherent, with its exact (possibly non-radical) stalk ideals. -/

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

theorem conductor_annihilator (c : ℂ →+* Coeff A.R ⊤) (p : X) :
    conductorIdeal A p = StalkAnnihilator.atPoint c (defect A) p :=
  direct_annihilator (projectionMap A) c p

abbrev conductorSheaf (a : Atlas A) : (SheafOfModules.unit A.R).Submodule :=
  IdealFamily.idealSheaf a.scalars (conductorIdeal A)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem conductor_local (a : Atlas A) : IdealFamily.Local (conductorIdeal A) := by
  rw [show conductorIdeal A = StalkAnnihilator.atPoint a.scalars (defect A)
    from funext (conductor_annihilator a.scalars)]
  exact StalkAnnihilator.equations A.trivialThickening a.scalars (coherent_defect a)

theorem conductor_coherent (a : Atlas A) : Coherent A.R (conductorSheaf a).toSheafOfModules :=
  ((conductor_local a).prescription a.scalars).coherent a.scalars a.coherent

theorem conductor_quotient (a : Atlas A) : Coherent A.R (cokernel (conductorSheaf a).ι) :=
  cokernel_coherent _ (conductor_coherent a).1 a.coherent
end Oka.Grauert.Normalize
