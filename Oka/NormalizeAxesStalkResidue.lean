module

public import Oka.NormalizeConductorModel
public import Oka.NormalizeAxesResidue
public import Oka.NormalizeAxesNormalization

/-! The actual conductor square at a crossing, with reduced residue algebra. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
variable [Nontrivial E] [Nontrivial F]

namespace TwoAxes

def comparison :
    Conductor.Identification (baseStalk (target E F) (origin E F))
      (imageStalk (target E F) (origin E F)) (regularRing E F) (weakRing E F) :=
  subspaceConductor (fun z _ => Crossing.analytic E F z) (origin E F)

theorem conductor_isMaximal : (conductorIdeal (target E F) (origin E F)).IsMaximal :=
  (comparison E F).maximal (lower_maximal E F)

def baseResidue : conductorBase (target E F) (origin E F) ≃+* ℂ :=
  (comparison E F).downstairs.trans (scalar E F)

def imageResidue : conductorImage (target E F) (origin E F) ≃+* ℂ × ℂ :=
  (comparison E F).upstairs.trans (pair E F)

theorem conductor_formula (r : conductorBase (target E F) (origin E F)) :
    imageResidue E F (conductorMap (target E F) (origin E F) r) =
      (baseResidue E F r,baseResidue E F r) :=
  (congrArg (pair E F) ((comparison E F).square_commutes r)).trans (diagonal E F _)

theorem reduced_residue : IsReduced (conductorImage (target E F) (origin E F)) := by
  constructor
  intro x h
  apply (imageResidue E F).injective
  rw [map_zero]
  exact (h.map (imageResidue E F)).eq_zero

end TwoAxes
end Oka.Grauert.Normalize
