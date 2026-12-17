module

public import ANNS.ChapterIII.ProjectiveChernClass

/-! # ANNS III.2.25. The three functions z⁻¹, z and −z² on the nonempty overlap -/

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

theorem first_entry (z : H 1) :
    lead (pivot (n := 1) 0) (normalizedVec 1 z) = z 0 :=
  other_entry 1 0 (by decide) z

theorem taut_change {x : Space 1} (hz : x ∈ (patch 1).source) (hw : x ∈ (patch 0).source) :
    (taut.data.transition (pivot 1) (pivot 0) x).val 0 0 = (coord 1 x)⁻¹ := by
  let z := patch 1 x
  have he : lead (pivot 0) (normalizedVec 1 z) ≠ 0 :=
    (first_entry z).trans_ne (overlap_ne (by decide : (1:Fin 2) ≠ 0) hz hw)
  have hd : lead (pivot 1) (normalizedVec 1 z) ≠ 0 :=
    (vector_at 1 z).trans_ne one_ne_zero
  have h := Tautological.transition_mk (basis 1) (e := pivot 0) (d := pivot 1)
    (v := normalizedVec 1 z) (vector_ne _ _) he hd
  rw [first_entry,show lead (pivot 1) (normalizedVec 1 z) = 1 from vector_at 1 z,one_div] at h
  refine ((congrArg (fun p ↦ (taut.data.transition (pivot 1) (pivot 0) p).val 0 0)
    ((patch 1).left_inv hz)).symm).trans h

theorem dual_change {x : Space 1} (hz : x ∈ (patch 1).source) (hw : x ∈ (patch 0).source) :
    (hyperplane.data.transition (pivot 1) (pivot 0) x).val 0 0 = coord 1 x := by
  have e := Presentation.Dual.transpose taut.data (i := pivot 1) (j := pivot 0) hz hw
  refine (congrArg (fun M : OneOne.Mat 1 ↦ M 0 0) e).trans ?_
  rw [Matrix.transpose_apply,Tautological.transition (basis 1) (e := pivot 1) (d := pivot 0) hz hw]
  change (ANNS.Projective.normalized (lead (pivot (n := 1) 1)) x) 0 = _
  rfl

theorem taut_value (z : Ann) : (tautCharts.map z : ℂ) = z.val⁻¹ := by
  rw [tautCharts.value]
  exact (Presentation.Metric.native_coeff (L := taut.data) (pivot 1) (pivot 0)
    (annulusMap_mem 1 z) (annulusMap_mem 0 z)).trans
    ((taut_change (annulusMap_mem 1 z) (annulusMap_mem 0 z)).trans
      (congrArg Inv.inv (annulusMap_z z)))

theorem dual_value (z : Ann) : (dualCharts.map z : ℂ) = z.val := by
  rw [dualCharts.value]
  exact (Presentation.Metric.native_coeff (L := hyperplane.data) (pivot 1) (pivot 0)
    (annulusMap_mem 1 z) (annulusMap_mem 0 z)).trans
    ((dual_change (annulusMap_mem 1 z) (annulusMap_mem 0 z)).trans (annulusMap_z z))

theorem tangent_value (z : Ann) : (tangentCharts.map z : ℂ) = -z.val ^ 2 := by
  rw [tangentCharts.value]
  exact (tangent_change (by decide : (1:Fin 2) ≠ 0) (annulusMap_mem 1 z)
    (annulusMap_mem 0 z)).trans (congrArg (fun u : ℂ ↦ -u^2) (annulusMap_z z))


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
