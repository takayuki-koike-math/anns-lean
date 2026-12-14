module

public import ANNS.ChapterI.GreeneLineCoordinates
public import ANNS.ChapterI.ManifoldZeroCohomology

/-! # Smooth functions as zero-forms for the trivial unit line
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace FlatLine
open Module ExteriorSymbol ScalarLineForms ManifoldSimplexCurrents
open scoped ComplexConjugate
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a x : M} {p : ℕ} {U K : Set M} {f g : M → ℝ} {y : Chart n}

open ManifoldExteriorDerivative
attribute [local instance] Hodge.modelGroup Hodge.modelReal Hodge.modelComplex
  Hodge.oneGroup Hodge.oneReal Hodge.oneComplex Hodge.altGroup Hodge.altNorm Hodge.altComplex
variable (A : Centers n M)
open ManifoldZeroCohomology ContinuousAlternatingMap
variable {F G : M → ℂ}

variable (n) in
def asSection (F : M → ℂ) : Section (E := Chart n) (M := M) 0 :=
  fun x ↦ constOfIsEmpty ℝ _ _ (F x)

omit [IsManifold 𝓘(ℝ,Chart n) ∞ M] in
theorem asSection_coord (F : M → ℂ) (j : A.Index) (y : Chart n) :
    coordinate (A.chart j) (asSection n F) y =
      constOfIsEmpty ℝ (Chart n) (Fin 0) (F ((A.chart j).symm y)) := by
  ext v
  rfl

theorem asSection_smooth (hF : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ,ℂ) ∞ F) (j : A.Index) :
    ContDiffOn ℝ ∞ (coordinate (A.chart j) (asSection n F)) (A.chart j).target := by
  have h := contMDiffOn_iff_contDiffOn.mp (hF.comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas (A.modelCover.chart_smooth j)))
  exact (constOfIsEmptyLIE ℝ (Chart n) ℂ (Fin 0)).toContinuousLinearEquiv.contDiff.comp_contDiffOn h

def ofFunction (hF : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ,ℂ) ∞ F) : BundleConnection.Forms A 0 :=
  ofScalarSection A (asSection n F) (asSection_smooth A hF)

theorem scalar_ofFunction (hF : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ,ℂ) ∞ F) :
    scalarForm A (ofFunction A hF) = asSection n F := scalarForm_ofScalarSection A _ _

theorem value_ofFunction (hF : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ,ℂ) ∞ F) (x : M) :
    value A (ofFunction A hF) x = F x := by
  rw [value,scalar_ofFunction]
  rfl

theorem value_injective : Injective (value A) := by
  intro u v h
  apply scalarForm_injective A
  funext x
  ext t
  rw [show t = (fun i : Fin 0 ↦ i.elim0) from Subsingleton.elim _ _]
  exact congrFun h x

theorem value_zero (x : M) : value A 0 x = 0 := by
  change scalar n 0 x ((A.formCover (Fin 0)).globalEvaluation x 0) _ = _
  rw [_root_.map_zero,_root_.map_zero]
  rfl


theorem value_smooth (u : BundleConnection.Forms A 0) :
    ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ,ℂ) ∞ (value A u) := by
  intro x
  obtain ⟨j,hj⟩ := A.modelCover.covers x
  have h := (constOfIsEmptyLIE ℝ (Chart n) ℂ (Fin 0)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (coordinate_smooth A u j)
  have hd := (contMDiffOn_iff_contDiffOn.mpr h).comp
    (contMDiffOn_of_mem_maximalAtlas (A.modelCover.chart_smooth j)) (A.chart j).mapsTo
  apply ContMDiffOn.contMDiffAt _ ((A.chart j).open_source.mem_nhds hj)
  apply hd.congr
  intro z hz
  rw [← coordinate_value A u j hz]
  exact congrArg (coordinate (A.chart j) (scalarForm A u) (A.chart j z)) (Subsingleton.elim _ _)

theorem ofFunction_value (u : BundleConnection.Forms A 0) :
    ofFunction A (value_smooth A u) = u :=
  value_injective A (funext (value_ofFunction A _))

end FlatLine

end ANNS.GreeneWu
