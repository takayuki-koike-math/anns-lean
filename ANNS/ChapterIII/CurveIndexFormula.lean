module

public import ANNS.ChapterIII.PointTensorJump
public import ANNS.ChapterIII.PointIndexTranslation

/-! # ANNS III.2, (197). A point contributes one, including after an arbitrary line twist -/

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

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

open Principal
variable [CompactSpace X]

theorem subtract_point (x : X) (L : Picard.Classes A.object) :
    index A.object L = index A.object
      (L - lineOf A.manifold (single (point A.manifold ((A.pure_iff).mpr b) x))) + 1 := by
  let h := (A.pure_iff).mpr b
  let _ : T1Space A.object.space := inferInstanceAs (T1Space X)
  refine Quotient.inductionOn L ?_
  rintro ⟨M,m⟩
  have hk := Fiber.kernel_invertible (R:=A.object) x A.manifold h m
  change chi A.object M = index A.object (lineClass M m - _) + 1
  rw [← Fiber.kernel_class (R:=A.object) x A.manifold h m,index_line]
  exact Fiber.jump (R:=A.object) x m (finite_pair b hk) (finite_pair b m)

include b in
theorem increments : Increments A.manifold (index A.object) := by
  intro M P
  obtain ⟨x,rfl⟩ := point_surj A.manifold ((A.pure_iff).mpr b) P
  rw [subtract_point b x (M + _),add_sub_cancel_right]

omit [T2Space X] [SecondCountableTopology X] in
theorem carrierCompact (A : ComplexGeometry.Atlas X) : CompactSpace A.object.space := inferInstanceAs (CompactSpace X)
attribute [local instance] carrierCompact

include b in
theorem translate (L : Picard.Classes A.object) (D : Weil.Divisor A.object) :
    index A.object (L + lineOf A.manifold D) =
      index A.object L + ∑ P ∈ points D, D.val P :=
  increment_all (increments b) L D

variable [ConnectedSpace X]

include b in
theorem effective_of_positive (L : Picard.Classes A.object) (h : 0 < index A.object L) :
    ∃ D : Weil.Divisor A.object, Weil.Effective D ∧ lineOf A.manifold D = L := by
  let _ : PreconnectedSpace A.object.space := inferInstanceAs (PreconnectedSpace X)
  revert h
  refine Quotient.inductionOn L ?_
  rintro ⟨M,m⟩ h
  obtain ⟨s,hs⟩ := section_of_index m h b
  exact Section.effective_class s hs A.manifold m

include b in
theorem onto_divisors : Surjective (lineOf A.manifold) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  apply represented (increments b) (point A.manifold ((A.pure_iff).mpr b) x)
  intro M hp
  obtain ⟨D,_,e⟩ := effective_of_positive b M hp
  exact ⟨D,e⟩

def algebraicDegree : Picard.Classes A.object →+ ℤ :=
  normalized (increments b) (onto_divisors b)

theorem divisor_value (D : Weil.Divisor A.object) :
    algebraicDegree b (lineOf A.manifold D) = ∑ P ∈ points D,D.val P :=
  normalized_value (increments b) (onto_divisors b) D

theorem value_one (P : Weil.Component A.object) :
    algebraicDegree b (lineOf A.manifold (single P)) = 1 :=
  (normalized_value (increments b) (onto_divisors b) _).trans (mass_single P)

theorem surjective : Surjective (algebraicDegree b) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let P := point A.manifold ((A.pure_iff).mpr b) x
  intro z
  exact ⟨z • lineOf A.manifold (single P),by rw [map_zsmul,value_one,zsmul_eq_mul,Int.cast_id,mul_one]⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex