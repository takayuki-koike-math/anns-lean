module

public import ANNSUedaBridge.UedaSheafOperations

/-! # ANNS IV.6.4–5. Extension by a unitary flat invertible module on an actual open set. -/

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
open CategoryTheory.Limits
attribute [local instance] preserves
open Descent

def unitaryLine (L : Inv R) := SpaceBundle.Flat.definition_2_123 R L.val 1

theorem unitary_iff (L : Inv R) :
    unitaryLine L ↔ cl L ∈ PhaseRange R :=
  (FlatLines.image_iff_flat L.property).symm

structure ExtensionLine (f : T ⟶ R) (l : Pic T) where
  V : Opens R.space
  contains : base f ⊆ (V : Set R.space)
  L : Inv (R.restrict V)
  unitary : unitaryLine L
  same : cl (back (core f contains) L) = l

theorem extension_line [CompactSpace T.space] [T3Space R.space]
    (i : Injective f.val.base) (t : l ∈ PhaseRange T) : Nonempty (ExtensionLine f l) := by
  obtain ⟨a⟩ := lift_exists i t
  obtain ⟨L,e⟩ := exists_line (FlatLines.I (R.restrict a.V) a.flat)
  exact ⟨a.V,a.contains,L,(unitary_iff L).mpr ⟨a.flat,e.symm⟩,by
    rw [← pull_cl,e];exact a.same⟩

namespace ExtensionLine
variable (a : ExtensionLine f l)

def asLift : Lift f l where
  V := a.V
  contains := a.contains
  flat := ((unitary_iff a.L).mp a.unitary).choose
  same := by
    rw [((unitary_iff a.L).mp a.unitary).choose_spec,pull_cl,a.same]

theorem value : a.asLift.value = germ a.contains (cl a.L) := by
  exact congrArg (germ a.contains) ((unitary_iff a.L).mp a.unitary).choose_spec

theorem isomorphic [CompactSpace T.space] [T3Space R.space] (h : IsComplexSpace T)
    (i : Injective f.val.base) (b : ExtensionLine f l) :
    ∃ (W : Opens R.space) (_ : base f ⊆ (W : Set R.space)) (j : W ≤ a.V) (k : W ≤ b.V),
      Nonempty ((back (nest j) a.L).val ≅ (back (nest k) b.L).val) := by
  apply (germ_iso a.contains b.contains a.L b.L).mp
  rw [← value,← value]
  exact Lift.unique_value h i _ _

end ExtensionLine
end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
