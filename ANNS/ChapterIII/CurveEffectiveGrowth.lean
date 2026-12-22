module

public import ANNS.ChapterIII.CurveSectionInclusion

/-! # ANNS v1.2 p.517, III.2.178. Effectivity and the dimension of a space of sections -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
open Descent CurveIndex

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} (b : A.Pure 1)
attribute [local instance] CurveIndex.carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]


open Weil Principal

def monotoneTwists (A : Atlas X) : AddSubmonoid (Weil.Divisor A.object) where
  carrier := {D | ∀ L, hZero A.object L ≤ hZero A.object (L + lineOf A.manifold D)}
  zero_mem' L := by rw [map_zero,add_zero]
  add_mem' := by
    intro D E h k L
    change hZero A.object L ≤ hZero A.object (L + lineOf A.manifold (D+E))
    rw [map_add,← add_assoc]
    exact (h L).trans (k _)

include b in
omit [ConnectedSpace X] in
theorem monotone_of_effective (D : Weil.Divisor A.object) (hd : Effective D) :
    D ∈ monotoneTwists A := by
  rw [decomposition D (support_closed D).isCompact]
  apply AddSubmonoid.sum_mem
  intro P _
  have h : single P ∈ monotoneTwists A := fun L ↦ add_point b L P
  have he : D.val P = ((D.val P).toNat : ℤ) := (Int.toNat_of_nonneg (hd P)).symm
  rw [he,natCast_zsmul]
  exact (monotoneTwists A).nsmul_mem h _

include b in
theorem effective_section (D : Weil.Divisor A.object) (hd : Effective D) :
    1 ≤ hZero A.object (lineOf A.manifold D) := by
  have h := monotone_of_effective b D hd 0
  rwa [zero_add,hZero_trivial b] at h

include b in
theorem effective_class {L : Picard.Classes A.object} (hn : hZero A.object L ≠ 0) :
    ∃ D : Weil.Divisor A.object, Effective D ∧ lineOf A.manifold D = L := by
  let _ : PreconnectedSpace A.object.space := inferInstanceAs (PreconnectedSpace X)
  revert hn
  refine Quotient.inductionOn L ?_
  rintro ⟨M,m⟩ h
  by_cases e : ∃ s : (sections A.object).obj M, s ≠ 0
  · obtain ⟨s,hs⟩ := e
    exact Section.effective_class s hs A.manifold m
  push Not at e
  exact (h ((Scalar.zero_iff _ _ (finite_pair b m).1).mpr
    ⟨fun s t ↦ (e s).trans (e t).symm⟩)).elim

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes
