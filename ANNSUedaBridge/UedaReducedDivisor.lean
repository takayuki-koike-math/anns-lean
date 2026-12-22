module

public import ANNSUedaBridge.UedaComparisonNormal

/-! # ANNS IV.6.4–5. The Ueda line of a smooth reduced divisor in a complex surface. -/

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
    {F : Y → X} (a : A.Pure 2) (b : B.Pure 1)
    {L : HolBundle.Object A 1} {s : ∀ x,L.V x}

variable [T2Space X] [SecondCountableTopology X] [T2Space Y] [SecondCountableTopology Y]
    [CompactSpace Y]

variable {D : Weil.Divisor A.object} (d : Intersection.Reduced D) (m : B.Immersion A F)
    (reg : ∀ y,F y ∈ Reduction.regularPart A.object (Weil.support D))

abbrev normalOf := normal b (regular_divisor a d m reg)

abbrev divisorModule (D : Weil.Divisor A.object) : Inv A.object :=
  moduleOf (divisorLine (A:=A) D)

omit [T2Space Y] [SecondCountableTopology Y] [CompactSpace Y] in
theorem divisor_normal :
    Nonempty ((back (Atlas.morphism m.regular) (divisorModule D)).val ≅ (normalOf a b d m reg).sheaf) :=
  normal_identification b (regular_divisor a d m reg)

theorem reduced_hypersurface (i : Injective F) (z : range F = Weil.support D)
    (t : unitaryLine (moduleOf (normalOf a b d m reg))) :
    ∃ e : Extends (Atlas.morphism m.regular) (divisorModule D),
      Weil.support D ⊆ (e.V : Set A.object.space) ∧
      Nonempty ((back (core (Atlas.morphism m.regular) e.contains) e.L).val ≅
        (normalOf a b d m reg).sheaf) ∧
      Nonempty ((back (core (Atlas.morphism m.regular) e.contains)
        (ExtensionLine.tensorDual (divisorModule D) e)).val ≅ (neutral B.object).val) := by
  obtain ⟨e,u,j,_⟩ := normal_extension b (regular_divisor a d m reg) i t
  exact ⟨e,z.ge.trans e.contains,u,j⟩

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
