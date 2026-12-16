module

public import ANNS.ChapterII.AnnularLogSmooth
public import ANNS.ChapterII.LogFormPeriods
public import ANNS.ChapterII.AnnularPeriod

/-! # ANNS Exercise II.2, Appendix p.885. Compare the de Rham and integral solutions with the specified positive generator. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.AnnularExponential

open scoped Manifold ContDiff Topology
open ANNS.LineClass ANNS.AlgebraicTopology Bundle
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.ChapterII.OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext

attribute [local instance] sigma_plane
open Primitive.LogForm ManifoldSimplexCurrents SmoothSingular CechPeriod DegreeOne

def negativeForm (f : HU) : ManifoldDeRham.cycles centers 1 :=
  dlog (M := plane) ℂ (holomorphicMap f) (unit_smooth f) centers

def negativeClass (f : HU) : ManifoldDeRham.Cohomology centers 1 :=
  ManifoldDeRham.classOf centers 1 (negativeForm f)

theorem negativeForm_apply (f : HU) (x : plane) (v : Fin 1 → TangentSpace 𝓘(ℝ,ℂ) x) :
    scalarForm centers (negativeForm f).val x v =
      -((show ℂ from mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ)
        (fun y : plane ↦ (holomorphicMap f y).val) x (v 0)) / (LineClass.period * (holomorphicMap f x).val)) :=
  dlog_apply (M := plane) ℂ (holomorphicMap f) (unit_smooth f) centers x v

set_option maxRecDepth 3000 in
theorem exercise_II_2_deRham (f : HU) :
    formsToExt (M := plane) ℂ centers 1 (negativeClass f) =
      Sheaf.H.map (coefficient base (fromInteger ℂ 1)) 1 (delta f) := by
  rw [← delta_forget]
  exact Primitive.LogForm.exercise_II_2_deRham (M := plane) ℂ (holomorphicMap f)
    (unit_smooth f) centers

theorem exercise_II_2_loop (f : HU) (p : Path origin origin) :
    loopValue (X := plane) p ℂ (ordinaryPeriodCohomology centers 1 (negativeClass f)) =
      -(winding (loopClass (phaseLoop (holomorphicMap f) p)) : ℂ) :=
  Primitive.LogForm.exercise_II_2_loop (M := plane) ℂ (holomorphicMap f) (unit_smooth f) centers p

theorem exercise_II_2_positive (f : HU) :
    loopValue (X := plane) positiveLoop ℂ (ordinaryPeriodCohomology centers 1 (negativeClass f)) =
      (positive (delta f) : ℂ) := by
  rw [exercise_II_2_loop,exercise_II_2_i,Int.cast_neg]
  rfl

theorem exercise_II_2_coordinate_form :
    loopValue (X := plane) positiveLoop ℂ (ordinaryPeriodCohomology centers 1
      (negativeClass coordinate)) = -1 := by
  rw [exercise_II_2_positive,exercise_II_2_ii_boundary,Int.cast_neg,Int.cast_one]

end ANNS.ChapterII.AnnularExponential
