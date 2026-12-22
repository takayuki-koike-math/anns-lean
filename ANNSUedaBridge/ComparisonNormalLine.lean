module

public import ANNSUedaBridge.UedaComparisonTheorem
public import ANNS.ChapterIII.AdjunctionNormal
public import ANNS.ChapterIII.AdjunctionReduced

/-! # ANNS IV.6.4–5. For a smooth curve on a surface, the restriction is the tangent quotient. -/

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

abbrev moduleOf (L : HolBundle.Object A 1) : Inv A.object := ⟨L.sheaf,L.rank⟩

variable (c : RegularZero (B:=B) a F L s)

abbrev immersion : B.object ⟶ A.object := Atlas.morphism c.immersion.regular

theorem immersion_base (y : Y) : (immersion c).val.base y = F y := rfl

theorem normal_identification :
    Nonempty ((back (immersion c) (moduleOf L)).val ≅ (normal b c).sheaf) := by
  apply (Descent.class_eq_iff (back (immersion c) (moduleOf L)).property (normal b c).rank).mp
  exact (pull_cl (immersion c) (moduleOf L)).symm.trans (normal_class b c).symm

theorem normal_unitary :
    unitaryLine (back (immersion c) (moduleOf L)) ↔ unitaryLine (moduleOf (normal b c)) := by
  have e : cl (back (immersion c) (moduleOf L)) = cl (moduleOf (normal b c)) :=
    (Descent.class_eq_iff _ _).mpr (normal_identification b c)
  rw [unitary_iff,unitary_iff,e]

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
