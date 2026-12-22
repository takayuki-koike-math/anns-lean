module

public import ANNS.ChapterIII.FiberRefineOpen

/-! # ANNS III.2, equation (218). A natural topology on derived H¹, independent of the countable Leray cover. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.UnionOne

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open Set Function
attribute [local instance] OrderedCech.has_ext
open ANNS.ChapterIII.Bumping
open OrderedCech.Comparison.Along
open OrderedCech.Comparison.Trace
open OrderedCech.Comparison.FrechetCech
open Oka.Grauert Oka.Stein
variable {X : AnalyticSpace} {I J : Type} {U : I → Opens X} {V : J → Opens X}
variable {W Z : Opens X} (M : SheafOfModules.{0} X.R)
open ANNS.ChapterIII.SectionTopology Oka.Grauert.AnalyticSpace Oka.Grauert.Serre Oka.Transfer
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech Topology
open CategoryTheory.Abelian
variable [Cech.Models (X := X) M]

open Topology

abbrev byCover (e : iSup U = W) : TopologicalSpace (atOpen (X := X) M W 1) :=
  TopologicalSpace.coinduced (classMap (X := X) M e) inferInstance

abbrev topology (W : Opens X) : TopologicalSpace (atOpen (X := X) M W 1) :=
  byCover (X := X) M (chosen (X := X) W).covers

theorem induced_cont [Countable I] [Countable J] (e : iSup U = W) (f : iSup V = Z)
    (d : W ≤ Z) (s : Surjective (classMap (X := X) M e)) :
    let _ := byCover (X := X) M e
    Continuous (restrictDerived (X := X) M d 1 ∘ classMap (X := X) M f) := by
  let _ := byCover (X := X) M e
  exact transfer_continuous (X := X) M e f d s id continuous_coinduced_rng

theorem byCover_le [Countable I] [Countable J] (e : iSup U = W) (f : iSup V = W)
    (s : Surjective (classMap (X := X) M e)) :
    byCover (X := X) M f ≤ byCover (X := X) M e := by
  let _ := byCover (X := X) M e
  have c : Continuous (classMap (X := X) M f) :=
    (induced_cont (X := X) M e f le_rfl s).congr fun _ => restrict_id (X := X) M _
  exact continuous_iff_coinduced_le.mp c

theorem canonical_onto (W : Opens X) :
    Surjective (classMap (X := X) M (chosen (X := X) W).covers) :=
  classMap_onto (X := X) M _ ((chosen (X := X) W).leray (X := X) M)

theorem topology_eq [Countable I] (e : iSup U = W)
    (s : Surjective (classMap (X := X) M e)) :
    topology (X := X) M W = byCover (X := X) M e :=
  le_antisymm (byCover_le (X := X) M e _ s)
    (byCover_le (X := X) M _ e (canonical_onto (X := X) M W))

theorem quotient_map [Countable I] (e : iSup U = W)
    (s : Surjective (classMap (X := X) M e)) :
    let _ := topology (X := X) M W
    IsQuotientMap (classMap (X := X) M e) :=
  let _ := topology (X := X) M W
  ⟨⟨topology_eq (X := X) M e s⟩,s⟩

theorem leray_quotient [Countable I] (e : iSup U = W) (l : OnUnion (sheaf (X := X) M) U) :
    let _ := topology (X := X) M W
    IsQuotientMap (classMap (X := X) M e) :=
  quotient_map (X := X) M e (classMap_onto (X := X) M e l)

theorem classMap_continuous [Countable I] (e : iSup U = W) :
    let _ := topology (X := X) M W
    Continuous (classMap (X := X) M e) :=
  let _ := topology (X := X) M W
  continuous_iff_coinduced_le.mpr (byCover_le (X := X) M _ e (canonical_onto (X := X) M W))

theorem restriction_continuous (d : W ≤ Z) :
    let _ := topology (X := X) M W
    let _ := topology (X := X) M Z
    Continuous (restrictDerived (X := X) M d 1) := by
  let _ := topology (X := X) M W
  let _ := topology (X := X) M Z
  apply (quotient_map (X := X) M _ (canonical_onto (X := X) M Z)).continuous_iff.mpr
  exact induced_cont (X := X) M _ _ d (canonical_onto (X := X) M W)

end ANNS.ChapterIII.FiberExpansion.UnionOne

