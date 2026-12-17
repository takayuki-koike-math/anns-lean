module

public import ANNS.ChapterIII.ProjectiveChange

/-! # ANNS III.2.25. Inversion transports integrability to either chart -/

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

theorem consistent_integrable {f : ChartField} (hf : Consistent f)
    {j : Fin 2} (hj : Integrable (chartDensity (f j))) (i : Fin 2) :
    Integrable (chartDensity (f i)) := by
  by_cases hne : i = j
  · rwa [hne]
  have e := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul MeasureTheory.volume
    (show MeasurableSet punctured from (measurableSet_singleton (0 : ℂ)).compl)
    inversion_diff inv_injective.injOn (chartDensity (f j))
  rw [inversion_image,IntegrableOn,IntegrableOn,Measure.restrict_eq_self_of_ae_mem full] at e
  apply (e.mp hj).congr
  filter_upwards [full] with z hz
  rw [hf i j hne z hz,smul_eq_mul,inversion_jacobian hz]

def lineMap : ℂ →L[ℝ] H 1 :=
  ContinuousLinearMap.pi (fun _ ↦ ContinuousLinearMap.id ℝ ℂ)

theorem local_smooth {U : Opens (H 1)} (hu : ∀ z, z ∈ U)
    (u : Local U) (l : Alg 1 →ₗ[ℂ] ℂ) :
    ContDiff ℝ ∞ (fun z : ℂ ↦ l (evaluate U (lineHomeo z) u)) := by
  have hs : ContDiff ℝ ∞ (fun y ↦ l (evaluate U y u)) := contDiff_iff_contDiffAt.mpr
    fun y ↦ (smooth_coordinate u l).contDiffAt (U.isOpen.mem_nhds (hu y))
  exact hs.comp lineMap.contDiff

theorem continuous_area (v : Forms k) (i : Fin 2) :
    Continuous (chartDensity (view k v i)) :=
  continuous_const.mul (Complex.continuous_re.comp
    (local_smooth (display_full i) (v.val ⟨tangentChart i,le_top⟩)
      (Bidegree.density 1)).continuous)

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
