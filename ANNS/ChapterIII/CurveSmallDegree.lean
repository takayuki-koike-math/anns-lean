module

public import ANNS.ChapterIII.CurveVeryAmple

/-! # ANNS III.2.177. Two independent sections force strictly positive degree -/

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

attribute [local instance] carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]
open Cartier Cartier.Twist Principal KodairaEmbedding
variable (L : HolBundle.Object A 1)

theorem effective_zero (D : Weil.Divisor A.object) (hD : Weil.Effective D)
    (hd : algebraicDegree b (lineOf A.manifold D) ≤ 0) : D = 0 := by
  rw [divisor_value] at hd
  refine Weil.ext fun P => ?_
  change D.val P = 0
  by_contra hn
  exact hn (le_antisymm ((Finset.single_le_sum (f:=D.val)
    (fun Q _ => hD Q) ((mem_points D P).mpr hn)).trans hd) (hD P))

theorem trivial_of_section {M : Mod A.object} (m : Modules.Invertible M)
    (hd : algebraicDegree b (lineClass M m) ≤ 0) (s : (sections A.object).obj M)
    (hs : s ≠ 0) : lineClass M m = 0 := by
  let _ : PreconnectedSpace A.object.space := inferInstanceAs (PreconnectedSpace X)
  obtain ⟨D,hD,e⟩ := Section.effective_class s hs A.manifold m
  rw [← e,effective_zero b D hD (e.symm ▸ hd),map_zero]

theorem small_degree (u : Picard.Classes A.object)
    (hd : algebraicDegree b u ≤ 0) : hZero A.object u ≤ 1 := by
  revert hd
  refine Quotient.inductionOn u ?_
  rintro ⟨M,m⟩ hd
  change hZero A.object (lineClass M m) ≤ 1
  by_cases h : ∃ s : (sections A.object).obj M,s ≠ 0
  · obtain ⟨s,hs⟩ := h
    rw [trivial_of_section b m hd s hs,hZero_trivial b]
  push Not at h
  rw [hZero_line,(Scalar.zero_iff _ _ (finite_pair b m).1).mpr
    ⟨fun s t => (h s).trans (h t).symm⟩]
  exact Nat.zero_le _

omit [ConnectedSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X] in
theorem sections_dimension : hZero A.object (Line.cl L) = Module.finrank ℂ (Global L) :=
  (hZero_group (A:=A) L.rank).trans (hzero L).finrank_eq

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex
