module

public import ANNS.ChapterIII.ProjectiveStokes
public import ANNS.ChapterIII.ProjectiveSigns
public import ANNS.ChapterIII.ChernRepresentative

/-! # ANNS III.2.25. The integral cohomology pairing and the positive generator -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace LineDegree

open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas ExponentialSequence
attribute [local instance] OrderedCech.has_ext

variable {ι κ τ : Type}

open ProjectiveMetric ProjectiveMetric.Annuli AnnularExponential ANNS.LineClass

open ProjectiveAtlas HolBundle
open scoped LinearAlgebra.Projectivization
set_option maxRecDepth 4096

open Presentation

/-- Extend the coefficients to ℝ, pass to real differential forms, and integrate.
The orientation is fixed by dx ∧ dy in each complex chart. -/
def period : H2 →+ ℝ :=
  integralDR.toAddMonoidHom.comp
    ((Presentation.deRhamTwo (X := Line) tangent.data).symm.toAddMonoidHom.comp
      (Sheaf.H.map (integersReal Line) 2))

theorem period_tangent : period (integralC1 tangent) = 2 := by
  change integralDR ((Presentation.deRhamTwo (X := Line) tangent.data).symm
    (Presentation.realC1 (X := Line) tangent.data)) = 2
  rw [Presentation.Metric.realC1_representative (X := Line) fs]
  exact integrate_fs

theorem period_dual : period (integralC1 hyperplane) = 1 := by
  have h := period_tangent
  rw [tangent_twice,map_add] at h
  linarith

theorem period_taut : period (integralC1 taut) = -1 := by
  rw [inverse_classes,map_neg,period_dual]

theorem period_degree (z : H2) : period z = (degree z : ℝ) := by
  calc
    _ = period (degree z • integralC1 hyperplane) := congrArg period (positive_generator z)
    _ = _ := by rw [map_zsmul,period_dual,zsmul_eq_mul,mul_one]

theorem period_injective : Function.Injective period := by
  intro x y h
  rw [period_degree,period_degree] at h
  apply degree.injective
  exact_mod_cast h

theorem period_range : Set.range period = Set.range (Int.cast : ℤ → ℝ) := by
  ext r
  exact ⟨by rintro ⟨x,rfl⟩; exact ⟨degree x,(period_degree x).symm⟩,
    by rintro ⟨m,rfl⟩; exact ⟨degree.symm m,by rw [period_degree,degree.apply_symm_apply]⟩⟩


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
