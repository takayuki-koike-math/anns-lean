module

public import Oka.NormalizeConductorModel
public import Oka.NormalizeCuspResidue
public import Oka.NormalizeCusp

/-! The actual conductor square at the cusp, with its nonreduced residue algebra. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap


namespace Cuspidal

def comparison : Conductor.Identification (baseStalk target origin) (imageStalk target origin)
    regularRing weakRing := subspaceConductor analytic origin

theorem conductor_isMaximal : (conductorIdeal target origin).IsMaximal :=
  comparison.maximal lower_maximal

def baseResidue : conductorBase target origin ≃+* ℂ := comparison.downstairs.trans scalar

def imageResidue : conductorImage target origin ≃+* DualNumber ℂ :=
  comparison.upstairs.trans dual

theorem conductor_formula (r : conductorBase target origin) :
    imageResidue (conductorMap target origin r) = (baseResidue r,0) := by
  exact (congrArg dual (comparison.square_commutes r)).trans (constant_residue _)

theorem nilpotent_residue : ∃ x : conductorImage target origin, x ≠ 0 ∧ x ^ 2 = 0 := by
  obtain ⟨x,h,k⟩ := conductor_nilpotent
  obtain ⟨z,rfl⟩ := comparison.upstairs.surjective x
  exact ⟨z,fun e => h (by rw [e,map_zero]),comparison.upstairs.injective (by rw [map_pow,k,map_zero])⟩

end Cuspidal
end Oka.Grauert.Normalize
