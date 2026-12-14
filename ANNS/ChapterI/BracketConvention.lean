module

public import ANNS.ChapterI.HermitianSignature

/-! # ANNS I.2.3 — brackets in the linear-first convention
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace

namespace ANNS.Conventions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- ANNS brackets for a complex inner product, reversing mathlib's arguments. -/
def bracket (x y : V) : ℂ := inner ℂ y x

theorem bracket_left (a : ℂ) (x y : V) : bracket (a • x) y = a * bracket x y :=
  inner_smul_right _ _ _

theorem bracket_right (a : ℂ) (x y : V) :
    bracket x (a • y) = (starRingEnd ℂ) a * bracket x y :=
  inner_smul_left _ _ _

theorem bracket_symm (x y : V) : (starRingEnd ℂ) (bracket y x) = bracket x y :=
  inner_conj_symm _ _

theorem bracket_add (x y z : V) : bracket (x+y) z = bracket x z + bracket y z :=
  inner_add_right _ _ _

end ANNS.Conventions
