module

public import ANNS.ChapterIII.CurveSectionZeros

/-! # ANNS v1.2 p.517, III.2.178. Summing the analytic orders in any local frames of the line bundle -/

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

attribute [local instance] CurveIndex.carrierCompact
variable [CompactSpace X]

variable (p : X → X) (q : X → L.data.I)

include hs in
theorem analytic_sum
    (hp : ∀ x, x ∈ (b.coord (p x)).source)
    (hq : ∀ x, x ∈ L.data.U (q x)) :
    ∑ x ∈ zeros b L s hs,
      ((analyticOrderAt (coefficient L s (q x) ∘ coordPath b (p x) x) 0).toNat : ℤ) =
        algebraicDegree b (Line.cl L) := by
  refine Eq.trans ?_ (mult_sum b L s hs)
  apply Finset.sum_congr rfl
  intro x _
  simp only [coefficient_order b L s hs (hp x) (hq x),ENat.toNat_natCast]

theorem zeros_card_le :
    ((zeros b L s hs).card : ℤ) ≤ algebraicDegree b (Line.cl L) := by
  have h : ∀ y ∈ zeros b L s hs, (1:ℤ) ≤ (mult L s y : ℤ) := by
    intro y hy
    have hm : mult L s y ≠ 0 := fun e ↦ (mult_zero_iff b L s hs y).mp e
      ((mem_zeros b L s hs y).mp hy)
    omega
  rw [← mult_sum b L s hs]
  simpa using Finset.sum_le_sum h

include hs in
theorem nowhere_iff :
    (∀ x, ev L x s ≠ 0) ↔ algebraicDegree b (Line.cl L) = 0 := by
  constructor
  · intro hn
    have he : zeros b L s hs = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun x hx ↦ hn x ((mem_zeros b L s hs x).mp hx))
    rw [← mult_sum b L s hs,he,Finset.sum_empty]
  intro hd x hx
  have h := zeros_card_le b L s hs
  have hp := Finset.card_pos.mpr ⟨x,(mem_zeros b L s hs x).mpr hx⟩
  omega

end ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder
