module

public import ANNS.ChapterIII.ProjectiveDifferentials
public import ANNS.ChapterIII.DensityInvariance

/-! # ANNS III.2.25. The full Jacobian rule on the punctured overlap -/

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

theorem view_change (v : Forms k) {i j : Fin 2} (hne : i ≠ j) {z : ℂ} (hz : z ≠ 0) :
    view k v i (lineHomeo z) =
      Bidegree.back (Jacobian.hol recip (lineHomeo z)) (view k v j (lineHomeo z⁻¹)) := by
  have hj := mem_display j z⁻¹
  rw [← other_point j i hne.symm hz] at hj
  have ht := realAt_overlap v (tangentChart i) (tangentChart j) (mem_display i z) hj
    (show affinePoint i z ∈ (⊤ : Opens (Space 1)) from trivial)
  have he : (tangentChart i).coords (tangentChart j) = recip := by
    change (tangentChart j).e ∘ (tangentChart i).e.symm = _
    rw [display_chart,display_chart,reciprocal _ _ hne]
  rw [view_at,view_at,← other_point j i hne.symm hz,ht,he,display_chart,affine_chart]

theorem view_consistent (v : Forms k) : Consistent (view k v) := by
  intro i j hne z hz
  rw [chartDensity,chartDensity,view_change v hne hz,area_eq,area_eq,density_back,
    Matrix.det_fin_one,Jacobian.hol_apply,show OneOne.e (0 : Fin 1) = Pi.single 0 1 by rfl,
    recip_derivative (show lineHomeo z 0 ≠ 0 from hz),
    Complex.normSq_eq_norm_sq,norm_neg,norm_inv,norm_pow,
    show lineHomeo z 0 = z from rfl,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,← inv_pow]
  ring

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
