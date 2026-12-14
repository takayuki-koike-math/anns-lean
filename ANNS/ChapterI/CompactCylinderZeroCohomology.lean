module

public import ANNS.ChapterI.CompactCylinderIsomorphism
public import ANNS.ChapterI.CylinderZeroHomotopy

/-! # The compactly supported zero-degree cohomology of a cylinder vanishes

A closed compactly supported zero-form is constant in the time direction.
It vanishes at time zero, so it vanishes everywhere. This proves the endpoint
needed to iterate the cylinder isomorphism without using negative degrees.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function Set TopologicalSpace MeasureTheory
open scoped ContDiff Distributions

namespace ANNS.CompactCylinder
open CompactDeRham FormHomotopy ExteriorDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (U : Opens E)

theorem closed_zero_form_eq_zero (η : Space (F := F) (cylinder U) 0)
    (hη : d (cylinder U) 0 η=0) : η=0 := by
  have hd (z : ℝ × E) : extDeriv (η : (ℝ × E) → _) z=0 := by
    have h := congrArg (fun a : Space (F := F) (cylinder U) 1 ↦ a z) hη
    change testD (ℝ × E) F 0 (cylinder U) η z=0 at h
    simpa only [testD_apply] using h
  apply TestFunction.ext
  rintro ⟨t,x⟩
  change η (t,x)=0
  have h := cylinder_homotopy_zero (E := E) (F := F) (a := 0) (b := t)
    (U := Set.univ) isOpen_univ η.contDiff.contDiffOn (subset_univ _) (mem_univ x)
  have hh : horizontal (η (t,x))=0 := by
    simpa [cylinderIntegral,parameterIntegral,hd,(endpoint_zero U η x).1] using h.symm
  rw [← horizontalLift_horizontal_zero (η (t,x)),hh,map_zero]

local instance : AddCommGroup (cycles (F := F) (cylinder U) 0) :=
  (cycles (F := F) (cylinder U) 0).addCommGroup
local instance : Module ℂ (cycles (F := F) (cylinder U) 0) :=
  (cycles (F := F) (cylinder U) 0).module

theorem zero_cohomology_subsingleton : Subsingleton (Cohomology (F := F) (cylinder U) 0) := by
  let : Subsingleton (cycles (F := F) (cylinder U) 0) := ⟨fun η ζ ↦ by
    apply Subtype.ext
    exact (closed_zero_form_eq_zero U η.val η.property).trans
      (closed_zero_form_eq_zero U ζ.val ζ.property).symm⟩
  infer_instance

end ANNS.CompactCylinder
