module

public import ANNSUedaBridge.UnitaryNearCenter

/-! # ANNS IV.6.4–5. Uniqueness up to unitary flat isomorphism as a germ. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.AlgebraicTopology ANNS.LineClass ANNS.CousinData ANNS.CousinData.Flat
open Potentials FlatLines OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterII.Transition FlatClass FlatClass.Extension
open scoped Classical
namespace ComparisonLine
attribute [local instance] has_ext
variable {R T : LocRingSpC} {X : TopCat.{0}} {Z : Set X}
set_option maxHeartbeats 440000
set_option maxRecDepth 5500
variable {Y : TopCat.{0}}
open LocRingSpC
attribute [local instance] OpenLift.incl_open
variable {S : LocRingSpC} {U V W : Opens R.space}

variable (f : T ⟶ R)
open SpaceBundle
variable {f}

variable {l : Pic T}

namespace Lift
variable [CompactSpace T.space] [T3Space R.space]
    (h : IsComplexSpace T) (i : Injective f.val.base) (a b : Lift f l)

include i in
theorem restricts :
    FlatLines.I T (fromCenter f (identify i)
      (restrict (X:=R.space.toTopCat) a.contains a.flat)) = l :=
  (core_phase f _ (identify_apply i) a.contains a.flat).symm.trans a.same

include h i in
theorem unique :
    ∃ (D : Opens R.space) (_ : base f ⊆ (D : Set R.space)) (j : D ≤ a.V) (k : D ≤ b.V),
      restrict (X:=R.space.toTopCat) j a.flat = restrict (X:=R.space.toTopCat) k b.flat := by
  apply agree (X:=R.space.toTopCat) (base_compact f) a.contains b.contains
  apply (fromCenter f (identify i)).injective
  exact FlatLines.lemma_2_130 h ((a.restricts i).trans (b.restricts i).symm)

include h i in
theorem holomorphic :
    ∃ (D : Opens R.space) (_ : base f ⊆ (D : Set R.space)) (j : D ≤ a.V) (k : D ≤ b.V),
      pull (nest j) (FlatLines.I (R.restrict a.V) a.flat) =
        pull (nest k) (FlatLines.I (R.restrict b.V) b.flat) := by
  obtain ⟨D,d,j,k,e⟩ := unique h i a b
  exact ⟨D,d,j,k,(nest_phase j a.flat).trans
    ((congrArg (FlatLines.I (R.restrict D)) e).trans (nest_phase k b.flat).symm)⟩

end Lift
end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
