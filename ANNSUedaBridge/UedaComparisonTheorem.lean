module

public import ANNSUedaBridge.UedaTensorFormula

/-! # ANNS IV.6.4–5. Existence and independence on a complex space, in any dimension. -/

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

/-- No choice of isomorphism on the center is part of this definition. -/
abbrev Extends (f : T ⟶ R) (L : Inv R) := ExtensionLine f (centerClass f L)

variable [CompactSpace T.space] (r : IsComplexSpace R) (h : IsComplexSpace T)
    (i : Injective f.val.base) (L : Inv R) (t : unitaryLine (back f L))

include r i t in
theorem extension_exists : Nonempty (Extends f L) := by
  let := ambient_regular r
  exact extension_line i ((unitary_iff _).mp t)

include r h i t in
theorem unique_sheaf (a b : Extends f L) :
    ∃ (W : Opens R.space) (_ : base f ⊆ (W : Set R.space)) (j : W ≤ a.V) (k : W ≤ b.V),
      Nonempty ((back (nest j) (ExtensionLine.tensorDual L a)).val ≅
        (back (nest k) (ExtensionLine.tensorDual L b)).val) := by
  let := ambient_regular r
  apply (germ_iso a.contains b.contains _ _).mp
  exact (ExtensionLine.formula_301 L h i a t).trans (ExtensionLine.formula_301 L h i b t).symm

include r h i t in
theorem ueda_sheaf :
    ∃ a : Extends f L,
      Nonempty ((back (core f a.contains) a.L).val ≅ (back f L).val) ∧
      Nonempty ((back (core f a.contains) (ExtensionLine.tensorDual L a)).val ≅ (neutral T).val) ∧
      ∀ b : Extends f L,
        ∃ (W : Opens R.space) (_ : base f ⊆ (W : Set R.space)) (j : W ≤ a.V) (k : W ≤ b.V),
          Nonempty ((back (nest j) (ExtensionLine.tensorDual L a)).val ≅
            (back (nest k) (ExtensionLine.tensorDual L b)).val) := by
  obtain ⟨a⟩ := extension_exists r i L t
  exact ⟨a,(class_eq_iff _ _).mp a.same,ExtensionLine.tensor_center L a,
    unique_sheaf r h i L t a⟩

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
