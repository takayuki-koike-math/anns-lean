module

public import ANNSUedaBridge.ComparisonNormalLine

/-! # ANNS IV.6.4–5. Application to regular zero loci and the normal bundle. -/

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
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction
open HolBundle
variable {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X} {a : A.Pure 2} (b : B.Pure 1)
    {L : HolBundle.Object A 1} {s : ∀ x,L.V x}

variable [T2Space X] [SecondCountableTopology X] [T2Space Y] [SecondCountableTopology Y]
    [CompactSpace Y]

variable (c : RegularZero (B:=B) a F L s) (i : Injective F)
    (t : unitaryLine (moduleOf (normal b c)))

include i t in
theorem normal_extension :
    ∃ d : Extends (immersion c) (moduleOf L),
      Nonempty ((back (core (immersion c) d.contains) d.L).val ≅ (normal b c).sheaf) ∧
      Nonempty ((back (core (immersion c) d.contains)
        (ExtensionLine.tensorDual (moduleOf L) d)).val ≅ (neutral B.object).val) ∧
      ∀ e : Extends (immersion c) (moduleOf L),
        ∃ (W : Opens X) (_ : range F ⊆ (W : Set X)) (j : W ≤ d.V) (k : W ≤ e.V),
          Nonempty ((back (nest j) (ExtensionLine.tensorDual (moduleOf L) d)).val ≅
            (back (nest k) (ExtensionLine.tensorDual (moduleOf L) e)).val) := by
  let : CompactSpace B.object.space := inferInstanceAs (CompactSpace Y)
  obtain ⟨d,⟨g⟩,z,u⟩ := ueda_sheaf (f:=immersion c) (example_2_31_i A.manifold)
    (example_2_31_i B.manifold) i (moduleOf L) ((normal_unitary b c).mpr t)
  obtain ⟨n⟩ := normal_identification b c
  exact ⟨d,⟨g ≪≫ n⟩,z,u⟩

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
