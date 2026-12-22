module

public import ANNS.ChapterIII.ConformalBundle

/-! # ANNS III.2.76. Identifying the computed operator with the native Riemannian Laplacian from I.8.66. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic.Metrics

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

open OneOne FubiniStudy

variable {n : ℕ}

set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1900000

open Bundle Bornology ANNS.GreeneWu ANNS.EllipticLocal
open scoped Manifold Bundle

set_option backward.defeqAttrib.useBackward true
open ANNS.RiemannianDensity

attribute [local instance] bundle

theorem bundle_smooth : IsContMDiffRiemannianBundle 𝓘(ℝ,R4) ∞ R4
    (fun x : R4 ↦ TangentSpace 𝓘(ℝ,R4) x) := by
  unfold bundle
  infer_instance

theorem native_gram (p x : R4) : Beltrami.gram 4 p x = gram x := by
  ext i j
  rw [Beltrami.gram,gramMatrix,Matrix.gram_apply]
  let e := trivializationAt R4 (TangentSpace 𝓘(ℝ,R4)) p
  change inner ℝ (e.symmL ℝ x (Pi.basisFun ℝ (Fin 4) i)) (e.symmL ℝ x (Pi.basisFun ℝ (Fin 4) j)) = _
  rw [bundle_inner]
  have he : e.symmL ℝ x = (1 : R4 →L[ℝ] R4) := TangentBundle.symmL_model_space p x
  rw [he]
  exact product_basis x i j

theorem native_density (p x : R4) : (Beltrami.chartOp 4 p).ρ x = volumeDensity x := by
  rw [Beltrami.density_formula (show x ∈ (chartAt (Chart 4) p).target from mem_univ _),
    native_gram,volumeDensity]

theorem native_operator (p : R4) : Beltrami.chartOp 4 p = metric := by
  have h := funext (native_density p)
  change Divergence.mk (Beltrami.chartOp 4 p).ρ (fun x ↦ (Beltrami.gram 4 p x)⁻¹) = _
  rw [h,funext (native_gram p)]
  rfl

theorem native_lap (x : R4) : Beltrami.lap 4 linear x = -2 * Real.exp (-2 * x 0) := by
  rw [Beltrami.lap,Beltrami.chartLap,native_operator]
  exact conformal_laplacian x

theorem example_2_76 (x : R4) :
    At u (join 2 x) ∧ Beltrami.lap 4 linear x ≠ 0 := by
  rw [native_lap]
  exact ⟨linear_pluri _,mul_ne_zero (by norm_num) (Real.exp_pos _).ne'⟩

end ANNS.ChapterIII.Pluriharmonic.Metrics
