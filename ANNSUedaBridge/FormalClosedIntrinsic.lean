module

public import ANNSUedaBridge.FormalClosedInherited
public import ANNSUedaBridge.FormalSpaceStalkSquare

/-! # ANNS IV.2.17. Intrinsic powers under a closed quotient with full support -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

namespace ClosedFormal
open JetStage

open Cartier.Pullback

theorem inherited_support (J : DefiningIdeal R) :
    (inherited J).support = Set.univ := by
  apply eq_univ_of_forall
  intro p
  have e : p ∈ (Intrinsic.ideal J.object).support := by rw [Intrinsic.support]; trivial
  exact fun t => e (top_unique (t ▸ inherited_le J p))

theorem onto (hs : D.support = Set.univ) :
    Surjective D.inclusionMap.val.base :=
  Set.range_eq_univ.mp (D.inclusion_range.trans hs)

theorem intrinsic_image (hs : D.support = Set.univ) :
    imageIdeal D (Intrinsic.ideal R) = Intrinsic.ideal D.object := by
  apply DefiningIdeal.ext_stalk
  intro p
  refine le_antisymm (inherited_le D p) ?_
  unfold imageIdeal
  rw [extended_stalk]
  intro a ha
  obtain ⟨b,rfl⟩ := D.germRestrict_surjective p a
  exact Ideal.mem_map_of_mem _ ((Intrinsic.vanish_homeo D.inclusionMap
    D.inclusion_closed.isInducing (onto hs) p b).mp ha)

theorem intrinsic_thick_image (hs : D.support = Set.univ) (n : ℕ) :
    imageIdeal D (thick (Intrinsic.ideal R) n) = thick (Intrinsic.ideal D.object) n := by
  rw [image_thick,intrinsic_image hs]

theorem vanish_of_le (h : ∀ x, D.atPoint x ≤ J.atPoint x) :
    D.Vanishes J.inclusionMap := by
  rw [DefiningIdeal.vanishes_stalk]
  exact fun p => (h p.val).trans (J.germRestrict_ker p).ge

theorem matching (hs : D.support = Set.univ) (n : ℕ) :
    ClosedChart.Matches (thick (Intrinsic.ideal R) n)
      (thick (Intrinsic.ideal D.object) n) D.inclusionMap := by
  rw [← intrinsic_thick_image hs n]
  exact fun _ f => Resolution.StrictBlowup.Product.pull_vanishes f _ _

end ClosedFormal
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
