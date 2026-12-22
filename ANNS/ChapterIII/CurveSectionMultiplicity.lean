module

public import ANNS.ChapterIII.CurvePointExponent
public import ANNS.ChapterIII.KodairaSectionSpace
public import ANNS.ChapterIII.BundleBaseChange

/-! # ANNS v1.2 p.517, III.2.178. Coordinate order of an actual holomorphic section -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

open Set Filter ANNS.ChapterIII
open scoped Topology Classical ENat
namespace ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder

open ComplexTangent VanishingOrder


open TopologicalSpace CategoryTheory AlgebraicGeometry Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterII.SheafModules
open Atlas AnalyticGeometry LocalCoordinates
open QuotientCoherence (germAt)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} (b : A.Pure 1)
    {i x : X} {U : Opens X}

open AnalyticGeometry.CurveIndex
open Descent Descent.Frame
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext

open HolBundle HolBundle.Presentation KodairaEmbedding
variable (L : HolBundle.Object A 1) (s : Global L) {j : L.data.I}

abbrev secOf : sec L.sheaf ⊤ := (L.data.fromSheaf ⊤).symm s

theorem secOf_ne (hs : s ≠ 0) : secOf L s ≠ 0 := by
  intro h
  apply hs
  rw [← (L.data.fromSheaf ⊤).apply_symm_apply s]
  change L.data.fromSheaf ⊤ (secOf L s) = 0
  rw [h,map_zero]

abbrev family := Section.equations (R:=A.object) L.data.frames.line (secOf L s)

abbrev equation (j : L.data.I) : A.Ring (L.data.U j) :=
  Section.localValue (R:=A.object) L.data.frames.line (secOf L s) j

def coefficient (j : L.data.I) (y : X) : ℂ :=
  L.data.read j y (ev L y s) 0

theorem equation_read (j : L.data.I) (y : L.data.U j) :
    (equation L s j).val y = coefficient L s j y.val := by
  unfold coefficient
  conv_rhs => rw [← (L.data.fromSheaf ⊤).apply_symm_apply s]
  rfl

theorem coefficient_good (hj : x ∈ L.data.U j) :
    A.Good (coefficient L s j) x :=
  Atlas.section_good (equation L s j) (equation_read L s j) hj

theorem coefficient_zero (hj : x ∈ L.data.U j) :
    coefficient L s j x = 0 ↔ ev L x s = 0 := by
  rw [coefficient,← L.data.read_localFrame hj]
  exact eval_zero_iff L (L.data.localFrame j) hj s

/-- The stalk definition, before assuming compactness or a nonzero section. -/
def orderAt (y : X) := pointOrder ((family L s).germ y)

theorem local_order (hi : x ∈ (b.coord i).source) (hj : x ∈ L.data.U j) :
    orderAt L s x = analyticOrderAt (coefficient L s j ∘ coordPath b i x) 0 := by
  refine (pointOrder_associated (Section.germ_assoc (R:=A.object) L.data.frames.line
    (secOf L s) (i:=j) ⟨x,hj⟩)).trans ?_
  exact stalk_order b hi hj (equation L s j) _ (equation_read L s j)

include b in
theorem order_zero_iff (x : X) : orderAt L s x = 0 ↔ ev L x s ≠ 0 := by
  obtain ⟨j,hj⟩ := L.data.cover x
  have ha := coordPath_analytic b (b.mem x) (coefficient_good L s hj)
  rw [local_order b L s (b.mem x) hj,ha.analyticOrderAt_eq_zero,
    Function.comp_apply,coordPath_zero b (b.mem x),Ne,coefficient_zero L s hj]

end ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder
