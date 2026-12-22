module

public import ANNS.ChapterIII.BoundedDefect
public import ANNS.ChapterIII.LighterSections

/-! # ANNS III.2.113. Bounds for changing vector and metric in a localized curvature error -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

variable {w : X → ℝ} {M : ℝ} (hw : WindowBound w M)

include hw in
theorem defect_compare (u v : L2Forms g h p q) :
    defect g h w u ≤ 2 * defect g h w v + 2 * M * ‖u-v‖ ^ 2 := by
  obtain ⟨hi,he⟩ := Represents.square g h (Represents.sub g h
    (sectionOf_rep g h u) (sectionOf_rep g h v))
  rw [defect,defect,← he,← integral_const_mul,← integral_const_mul,
    ← integral_add ((hw.defect_integrable g h v).const_mul 2) (hi.const_mul _)]
  refine integral_mono (hw.defect_integrable g h u)
    (((hw.defect_integrable g h v).const_mul 2).add (hi.const_mul _)) ?_
  intro x
  let U := sectionOf g h u x
  let V := sectionOf g h v x
  have hl : ‖U‖ ≤ ‖V‖ + ‖U - V‖ := by
    simpa only [add_sub_cancel] using norm_add_le V (U-V)
  have hs : ‖U‖ ^ 2 ≤ 2 * ‖V‖ ^ 2 + 2 * ‖U-V‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans (by nlinarith [sq_nonneg (‖V‖ - ‖U-V‖)])
  change w x * ‖U‖ ^ 2 ≤ 2 * (w x * ‖V‖ ^ 2) + 2 * M * ‖U-V‖ ^ 2
  refine (mul_le_mul_of_nonneg_left hs (hw.nonneg x)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right (hw.le x) (sq_nonneg ‖U-V‖)]

include hw in
theorem defect_lower {h k : P.Metric} (e : Lighter h k) (v : L2Forms g k p q) :
    defect g k w v ≤ defect g h w (lowerL2 g e p q v) +
      M * (‖v‖ ^ 2 - ‖lowerL2 g e p q v‖ ^ 2) := by
  obtain ⟨hi,he⟩ := Represents.square g k (sectionOf_rep g k v)
  obtain ⟨hj,hf⟩ := Represents.square g h (sectionOf_rep g h (lowerL2 g e p q v))
  have hi' : Integrable (fun a ↦ M * (‖sectionOf g k v a‖ ^ 2 -
      ‖sectionOf g h (lowerL2 g e p q v) a‖ ^ 2)) (dV g) := (hi.sub hj).const_mul M
  rw [defect,defect,← he,← hf,← integral_sub hi hj,← integral_const_mul,
    ← integral_add (hw.defect_integrable g h (lowerL2 g e p q v)) hi']
  refine integral_mono_ae (hw.defect_integrable g k v)
    ((hw.defect_integrable g h (lowerL2 g e p q v)).add hi') ?_
  filter_upwards [lowerL2_density g e v] with x hx
  rw [hx]
  have ht := mul_le_of_le_one_left (sq_nonneg ‖sectionOf g k v x‖) (e x)
  linarith only [mul_le_mul_of_nonneg_right (hw.le x) (sub_nonneg.mpr ht)]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
