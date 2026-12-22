module

public import ANNS.ChapterIII.DiskEmbeddedCriterion

/-! # ANNS III.2.88. The disk criterion on every complex space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6100
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function
open scoped Topology ContDiff Classical
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry AnalyticGeometry.Potentials
open Plurisubharmonic.Space
variable {m n : ℕ} {D : Opens (H m)} {V : Opens (H n)}
    {R : LocRingSpC} {J : DefiningIdeal (model V)}
    {w : J.object.space → WithBot ℝ} {f : H n → WithBot ℝ} {x : H n} {p : J.object.space}

/-- ANNS III.2.88 (Fornæss–Narasimhan), also on nonreduced complex spaces. -/
theorem theorem_2_88 (h : IsComplexSpace R)
    {u : R.space → WithBot ℝ} (hu : UpperSemicontinuous u) :
    PshOn (base h) u univ ↔ DiskTest R u :=
  Potentials.theorem_2_88 singular_disk_input h hu

theorem disks_iff (h : IsComplexSpace R) {u : R.space → WithBot ℝ} :
    PshOn (base h) u univ ↔ UpperSemicontinuous u ∧ DiskTest R u :=
  Potentials.disks_iff singular_disk_input h

end ANNS.ChapterIII.DiskExtension
