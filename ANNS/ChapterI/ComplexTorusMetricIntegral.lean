module

public import ANNS.ChapterI.ComplexTorusAtlasIntegral

/-! # The induced Riemannian density in the existing torus atlas integral

The displayed density is the square root of the Gram determinant of the
actual inverse-chart differential. It is proved equal to one, so the
existing finite-partition atlas integral with this metric equals Haar
integration. No metric-volume identity is supplied as an assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Topology TopologicalSpace Matrix
open scoped ContDiff Manifold

namespace ANNS.ComplexTorusNative
open WeakWirtinger

def smallChartGram {n : ℕ} (a y : Space n) : Matrix (Fin (2*n)) (Fin (2*n)) ℝ :=
  fun i j ↦ (flatMetric n).inner ((smallChart a).symm y)
    (ChartTangentMaps.inverseTangent (smallChart a) y (ComplexTorus.realBasis n i))
    (ChartTangentMaps.inverseTangent (smallChart a) y (ComplexTorus.realBasis n j))

theorem smallChartGram_eq_one {n : ℕ} (a y : Space n) (hy : y ∈ (smallChart a).target) :
    smallChartGram a y=1 := by
  have he := (covering n).tangentFrame_of_projection_inverse (smallChart a) (smallChart_symm a)
    ((smallChart a).symm y) ((smallChart a).map_target hy)
  rw [(smallChart a).right_inv hy] at he
  ext i j
  unfold smallChartGram
  rw [← he]
  change (covering n).flatInner _
    ((covering n).tangentFrame _ (ComplexTorus.realBasis n i))
    ((covering n).tangentFrame _ (ComplexTorus.realBasis n j))=(1 : Matrix _ _ ℝ) i j
  rw [(covering n).flatInner_frame]
  exact orthonormal_iff_ite.mp (ComplexTorus.realBasis n).orthonormal i j

def metricDensity {n : ℕ} (a y : Space n) : ℝ := Real.sqrt (smallChartGram a y).det

theorem metricDensity_eq_one {n : ℕ} (a y : Space n) (hy : y ∈ (smallChart a).target) :
    metricDensity a y=1 := by
  rw [metricDensity,smallChartGram_eq_one a y hy,Matrix.det_one,Real.sqrt_one]

def metricAtlasIntegral {n : ℕ} (f : TorusL2.Torus (2*n) → ℂ) : ℂ :=
  OrientedAtlasIntegral.integral (smallChart (n := n)) volume (smallChart_cover n)
    (⊤ : Compacts (TorusL2.Torus (2*n)))
    (fun a y ↦ metricDensity a y • f (ComplexTorus.quotient n y))

theorem metricAtlasIntegral_eq_haar {n : ℕ} (f : TorusL2.Torus (2*n) → ℂ) (hf : Continuous f) :
    metricAtlasIntegral f=∫ x,f x ∂TorusL2.haar (2*n) := by
  rw [← atlas_integral_eq_haar f hf]
  apply OrientedAtlasIntegral.integral_congr_ae
  intro a
  filter_upwards [ae_restrict_mem (smallChart a).open_target.measurableSet] with y hy
  change metricDensity a y • f (ComplexTorus.quotient n y)=f (ComplexTorus.quotient n y)
  rw [metricDensity_eq_one a y hy,one_smul]

end ANNS.ComplexTorusNative
