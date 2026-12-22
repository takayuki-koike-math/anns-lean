module

public import ANNS.ChapterIII.CurveIndexDuality
public import ANNS.ChapterIII.SurfaceHodgeNumbers
public import ANNS.ChapterIII.AtlasContractible

/-! # ANNS Exercise III.2 and (220). The trivial line and the genus from Example III.2.127 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.NonnegativeCohomology
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

open DeRham ANNS.AlgebraicTopology
open scoped ContinuousMap

def genus (A : ComplexGeometry.Atlas X) : ℕ := number A 0 1

include b in
theorem trivial_dimensions :
    hZero A.object 0 = number A 0 0 ∧
    index A.object 0 = (number A 0 0 : ℤ) - genus A := by
  have e : lineClass (Line.trivial A).sheaf (Line.trivial A).rank =
      (0 : Picard.Classes A.object) := Line.zero A
  have h (q : ℕ) := (Serre.ordinary b (E:=Line.trivial A) (Iso.refl _) q).finrank_eq.symm
  rw [← e]
  constructor
  · exact (hZero_group _).trans (h 0)
  change (hZero A.object (lineClass (Line.trivial A).sheaf _) : ℤ) -
    Scalar.dim A.object.scalar ((first A.object).obj (Line.trivial A).sheaf) = _
  rw [hZero_group,hOne_group,h 0,h 1]
  rfl

variable [ConnectedSpace X]

include b in
theorem hZero_trivial : hZero A.object 0 = 1 := by
  let _ := A.locally_path_connected
  let _ : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let g := Tangent.Hermitian.choose b
  exact (trivial_dimensions b).1.trans (number_origin g g.kahler_curve)

include b in
theorem index_trivial : index A.object 0 = 1 - (genus A : ℤ) := by
  rw [(trivial_dimensions b).2,← (trivial_dimensions b).1,hZero_trivial b,Nat.cast_one]

theorem hZero_canonical : hZero A.object (canonicalClass b) = genus A := by
  have h := index_trivial b
  rw [index_rr b,sub_zero,hZero_trivial b,Nat.cast_one] at h
  omega

include b in
theorem genus_eq {g : ℕ} (e : X ≃ₕ Cell.Surface.Model g) : genus A = g := by
  let _ := A.locally_path_connected
  let _ : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact (example_2_127 (Tangent.Hermitian.choose b) e).2.1

include b in
theorem exercise_III_2_i {g : ℕ} (e : X ≃ₕ Cell.Surface.Model g) :
    index A.object 0 = 1 - (g : ℤ) ∧ hZero A.object 0 = 1 ∧
      hZero A.object (canonicalClass b) = g := by
  rw [index_trivial b,hZero_trivial b,hZero_canonical,genus_eq b e]
  exact ⟨rfl,rfl,rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex