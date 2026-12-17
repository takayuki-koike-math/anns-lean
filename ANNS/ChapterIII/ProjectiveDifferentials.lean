module

public import ANNS.ChapterIII.ProjectiveMass
public import ANNS.ChapterIII.RealAnyOverlap

/-! # ANNS III.2.25. Global differential forms on the projective line in the two affine charts -/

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

open Bidegree Presentation
set_option maxRecDepth 4096

abbrev Forms (k : ℕ) := tangent.data.RealForms ⊤ k

def view (k : ℕ) : Forms k →ₗ[ℝ] ChartField where
  toFun v i z := evaluate (tangentChart i).domain z (v.val ⟨tangentChart i,le_top⟩)
  map_add' v w := by
    funext i z
    exact map_add (evaluate (tangentChart i).domain z) _ _
  map_smul' c v := by
    funext i z
    exact (evaluate (tangentChart i).domain z).map_smul_of_tower c _

theorem mem_display (i : Fin 2) (z : ℂ) : affinePoint i z ∈ (tangentChart i).base := by
  rw [tangentChart,Tangent.curve_base,axis_chart]
  exact (patch i).map_target (mem_univ _)

theorem display_chart (i : Fin 2) : (tangentChart i).e = patch i :=
  axis_chart _

theorem display_full (i : Fin 2) (z : H 1) : z ∈ (tangentChart i).domain :=
  (Tangent.curve_domain _ _ _).mpr (full_target i z)

theorem view_at (v : Forms k) (i : Fin 2) (z : ℂ) :
    view k v i (lineHomeo z) = realAt v (tangentChart i) (affinePoint i z) := by
  rw [real_read v _ le_top (mem_display i z),
    show (tangentChart i).e (affinePoint i z) = lineHomeo z from
      by rw [display_chart,affine_chart]]
  rfl

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
