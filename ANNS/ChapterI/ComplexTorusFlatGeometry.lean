module

public import ANNS.ChapterI.ComplexTorusNativeEnergy
public import ANNS.ChapterI.AdditiveCoveringFlatMetric
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # The actual smooth flat torus metric and its coordinate volume density

The metric is induced by the derivative of the quotient projection. Its
Gram determinant is one in every covering chart and the real orthonormal
coordinate basis. Lebesgue measure on a fundamental cell pushes forward
to the same Haar measure used by the energy formula.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory Bundle Matrix
open scoped ContDiff Manifold

namespace ANNS.ComplexTorusNative
open WeakWirtinger

def flatMetric (n : ℕ) : ContMDiffRiemannianMetric 𝓘(ℝ,Space n) ∞ (Space n)
    (fun x : TorusL2.Torus (2*n) ↦ TangentSpace 𝓘(ℝ,Space n) x) := (covering n).flatMetric

theorem flatMetric_projection {n : ℕ} (x v w : Space n) :
    (flatMetric n).inner (ComplexTorus.quotient n x)
      (mfderiv 𝓘(ℝ,Space n) 𝓘(ℝ,Space n) (ComplexTorus.quotient n) x v)
      (mfderiv 𝓘(ℝ,Space n) 𝓘(ℝ,Space n) (ComplexTorus.quotient n) x w)=inner ℝ v w := by
  rw [← tangentFrame_quotient]
  exact (covering n).flatInner_frame _ v w

def chartGram {n : ℕ} (a : Space n) (x : TorusL2.Torus (2*n)) :
    Matrix (Fin (2*n)) (Fin (2*n)) ℝ := fun i j ↦
  (flatMetric n).inner x
    (ChartTangentMaps.inverseTangent ((covering n).liftChart a)
      ((covering n).liftChart a x) (ComplexTorus.realBasis n i))
    (ChartTangentMaps.inverseTangent ((covering n).liftChart a)
      ((covering n).liftChart a x) (ComplexTorus.realBasis n j))

theorem chartGram_eq_one {n : ℕ} (a : Space n) (x : TorusL2.Torus (2*n))
    (hx : x ∈ ((covering n).liftChart a).source) : chartGram a x=1 := by
  ext i j
  unfold chartGram
  rw [← (covering n).tangentFrame_liftChart a x hx]
  change (covering n).flatInner x
    ((covering n).tangentFrame x (ComplexTorus.realBasis n i))
    ((covering n).tangentFrame x (ComplexTorus.realBasis n j))=(1 : Matrix _ _ ℝ) i j
  rw [(covering n).flatInner_frame]
  exact orthonormal_iff_ite.mp (ComplexTorus.realBasis n).orthonormal i j

theorem chart_volume_density {n : ℕ} (a : Space n) (x : TorusL2.Torus (2*n))
    (hx : x ∈ ((covering n).liftChart a).source) : Real.sqrt (chartGram a x).det=1 := by
  rw [chartGram_eq_one a x hx,Matrix.det_one,Real.sqrt_one]

def fundamentalCell {n : ℕ} (a : Fin (2*n) → ℝ) : Set (Space n) :=
  (ComplexTorus.coordinates n) ⁻¹' TorusL2.cell a

theorem fundamentalCell_measurePreserving {n : ℕ} (a : Fin (2*n) → ℝ) :
    MeasurePreserving (ComplexTorus.quotient n) (volume.restrict (fundamentalCell a))
      (TorusL2.haar (2*n)) :=
  (TorusL2.quotient_cell_measurePreserving a).comp
    ((ComplexTorus.coordinates_measurePreserving n).restrict_preimage (TorusL2.cell_measurable a))

theorem fundamentalCell_integral {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin (2*n) → ℝ) (f : TorusL2.Torus (2*n) → F)
    (hf : AEStronglyMeasurable f (TorusL2.haar (2*n))) :
    (∫ z in fundamentalCell a,f (ComplexTorus.quotient n z))=∫ x,f x ∂TorusL2.haar (2*n) := by
  have hmp := fundamentalCell_measurePreserving a
  have hf' : AEStronglyMeasurable f ((volume.restrict (fundamentalCell a)).map (ComplexTorus.quotient n)) := by
    rwa [hmp.map_eq]
  simpa only [hmp.map_eq] using (integral_map hmp.measurable.aemeasurable hf').symm

end ANNS.ComplexTorusNative
