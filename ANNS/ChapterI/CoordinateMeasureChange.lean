module

public import ANNS.ChapterI.LocallyLp
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # The actual image measure of a differentiable coordinate change

ANNS I.8.15 uses the Lebesgue measure class in each chart. The density below is
proved from mathlib's change-of-variables theorem, rather than postulated.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped ENNReal

namespace ANNS.CoordinateMeasureChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (e : OpenPartialHomeomorph E E)

def inverseJacobian (x : E) : ℝ := |(fderiv ℝ e.symm x).det|

/-- The pushforward on any measurable chart subset has the inverse-Jacobian density. -/
theorem map_restrict_eq_density (hψ : DifferentiableOn ℝ e.symm e.target)
    {S : Set E} (hS : MeasurableSet S) (hSU : S ⊆ e.source) :
    (μ.restrict S).map e =
      (μ.restrict (e '' S)).withDensity (fun x ↦ ENNReal.ofReal (inverseJacobian e x)) := by
  have hT : MeasurableSet (e '' S) :=
    hS.image_of_continuousOn_injOn (e.continuousOn.mono hSU) (e.injOn.mono hSU)
  have hTV : e '' S ⊆ e.target := image_subset_iff.mpr (fun _ hx ↦ e.map_source (hSU hx))
  have hST : e.symm '' (e '' S) = S := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      simpa only [e.left_inv (hSU hx)] using hx
    · intro x hx
      exact ⟨e x,⟨x,hx,rfl⟩,e.left_inv (hSU hx)⟩
  have hd : ∀ x ∈ e '' S,HasFDerivWithinAt e.symm (fderiv ℝ e.symm x) (e '' S) x := by
    intro x hx
    exact ((hψ x (hTV hx)).differentiableAt
      (e.open_target.mem_nhds (hTV hx))).hasFDerivAt.hasFDerivWithinAt
  have hm := map_withDensity_abs_det_fderiv_eq_addHaar μ hT.nullMeasurableSet hd
    (e.symm.injOn.mono hTV)
  rw [hST] at hm
  have hψm := (e.symm.continuousOn.mono hTV).aemeasurable (μ := μ) hT
  have hφm := (e.continuousOn.mono hSU).aemeasurable (μ := μ) hS
  have hφm' : AEMeasurable e (Measure.map e.symm ((μ.restrict (e '' S)).withDensity
      (fun x ↦ ENNReal.ofReal |(fderiv ℝ e.symm x).det|))) := by
    rw [hm]
    exact hφm
  change (μ.restrict S).map e = _
  rw [← hm]
  rw [hφm'.map_map_of_aemeasurable
    (hψm.mono_ac (withDensity_absolutelyContinuous _ _))]
  calc
    _ = Measure.map id ((μ.restrict (e '' S)).withDensity
        (fun x ↦ ENNReal.ofReal (inverseJacobian e x))) := by
      apply Measure.map_congr
      apply (withDensity_absolutelyContinuous _ _).ae_le
      filter_upwards [ae_restrict_mem hT] with x hx
      exact e.right_inv (hTV hx)
    _ = _ := Measure.map_id

/-- Differentiable inverse coordinate changes preserve the Lebesgue measure class. -/
theorem quasiMeasurePreserving (hψ : DifferentiableOn ℝ e.symm e.target) :
    QuasiMeasurePreserving e (μ.restrict e.source) (μ.restrict e.target) := by
  refine ⟨e.continuousOn.aemeasurable e.open_source.measurableSet,?_⟩
  rw [map_restrict_eq_density μ e hψ e.open_source.measurableSet subset_rfl,
    e.image_source_eq_target]
  exact withDensity_absolutelyContinuous _ _

end ANNS.CoordinateMeasureChange
