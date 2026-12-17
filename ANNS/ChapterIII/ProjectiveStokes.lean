module

public import ANNS.ChapterIII.PlaneDensityStokes
public import ANNS.ChapterIII.ProjectiveIntegral

/-! # ANNS III.2.25. Stokes on the projective line and descent to the de Rham quotient -/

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

theorem piece_stokes (v : Forms k) (i : Fin 2) :
    integrate (k+1) (tangent.data.realD ⊤ k (partition.piece v i)) = 0 := by
  rw [integrate_apply _ i]
  exact plane_stokes (display_full i) ((partition.piece v i).val ⟨tangentChart i,le_top⟩)
    (support_piece v i)

theorem stokes (v : Forms k) : integrate (k+1) (tangent.data.realD ⊤ k v) = 0 := by
  rw [← partition.pieces v,map_add,map_add,piece_stokes,piece_stokes,zero_add]

def integralDR : tangent.data.DR ⊤ 2 →ₗ[ℝ] ℝ :=
  (tangent.data.exactForms ⊤ 2).liftQ
    ((integrate 2).comp (tangent.data.ClosedReal ⊤ 2).subtype) (by
      rintro u ⟨v,rfl⟩
      exact LinearMap.mem_ker.mpr (stokes v))

theorem integralDR_class (v : tangent.data.ClosedReal ⊤ 2) :
    integralDR (tangent.data.drClass ⊤ 2 v) = integrate 2 v.val := rfl

theorem integralDR_fs : integralDR (fs.realClass ⊤) = 2 := integrate_fs

theorem integral_chern_any (h : tangent.data.Metric) :
    integrate 2 (h.chernReal ⊤) = 2 := by
  change integralDR (h.realClass ⊤) = 2
  rw [fs.mini_2_21 h ⊤,integralDR_fs]

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
