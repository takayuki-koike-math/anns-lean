module

public import ANNS.ChapterIII.CurveSectionMultiplicity

/-! # ANNS v1.2 p.517, III.2.178. Pointwise multiplicity and the class of the zero divisor -/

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

variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    (hs : s ≠ 0)

local instance preconnected : PreconnectedSpace A.object.space :=
  inferInstanceAs (PreconnectedSpace X)

abbrev divSection : Cartier.Divisor A.object :=
  Section.divisor (R:=A.object) L.data.frames.line (secOf L s) A.manifold (secOf_ne L s hs)

abbrev weilZeros : Weil.Divisor A.object := Cartier.toWeil A.manifold (divSection L s hs)

theorem class_zeros : lineOf A.manifold (weilZeros L s hs) = Line.cl L := by
  change Cartier.Twist.pic (Cartier.ofWeil A.manifold (Cartier.toWeil A.manifold
    (divSection L s hs))) = Descent.lineClass L.sheaf L.rank
  rw [Cartier.ofWeil_toWeil]
  exact Section.picard (R:=A.object) (M:=L.sheaf) L.data.frames.line
    (secOf L s) A.manifold (secOf_ne L s hs) L.rank

def mult (y : X) : ℕ := (orderAt L s y).toNat

include b hs in
theorem order_finite (y : X) : orderAt L s y ≠ ⊤ :=
  point_finite A.manifold (A.pure_iff.mpr b)
    (Section.regular (R:=A.object) L.data.frames.line (secOf L s)
      A.manifold (secOf_ne L s hs)) y

include b hs in
theorem mult_eq (y : X) : (mult L s y : ℕ∞) = orderAt L s y :=
  ENat.natCast_toNat (order_finite b L s hs y)

theorem weil_order (y : X) :
    CurveIndex.order A.manifold (A.pure_iff.mpr b) (weilZeros L s hs) y = (mult L s y : ℤ) :=
  family_order A.manifold (A.pure_iff.mpr b)
    (Section.regular (R:=A.object) L.data.frames.line (secOf L s)
      A.manifold (secOf_ne L s hs)) y

include hs in
theorem coefficient_order (hi : x ∈ (b.coord i).source) (hj : x ∈ L.data.U j) :
    analyticOrderAt (coefficient L s j ∘ coordPath b i x) 0 = mult L s x :=
  (local_order b L s hi hj).symm.trans (mult_eq b L s hs x).symm

end ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder
