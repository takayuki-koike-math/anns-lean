module

public import ANNS.ChapterIII.ProjectivePieces

/-! # ANNS III.2.25. Linear integral over the projective line, computed on either affine chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

open MeasureTheory

open Bidegree Bidegree.WithFrame Presentation
set_option maxRecDepth 4096

def integrate (k : ℕ) : Forms k →ₗ[ℝ] ℝ where
  toFun v := integral (view k v)
  map_add' v w := by
    change (∫ z, chartDensity (view k (v + w) 1) z) = _
    rw [density_add]
    exact integral_add (view_integrable v 1) (view_integrable w 1)
  map_smul' c v := by
    change (∫ z, chartDensity (view k (c • v) 1) z) = c • ∫ z, chartDensity (view k v 1) z
    simp only [chartDensity,map_smul,Pi.smul_apply]
    exact integral_smul c _

theorem integrate_apply (v : Forms k) (i : Fin 2) :
    integrate k v = chartIntegral (view k v) i :=
  integral_eq _ (view_consistent _) _

theorem integrate_fs : integrate 2 (fs.chernReal ⊤) = 2 := integral_chern

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
