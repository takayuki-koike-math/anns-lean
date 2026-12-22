module

public import ANNSUedaBridge.UedaExtensionRepresentative

/-! # ANNS IV.6.4–5. Actual comparison bundle and its restriction, without choosing a frame. -/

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
variable (u : base f ⊆ (U : Set R.space)) (L : Inv (R.restrict U))

abbrev centerLine : Inv T := back (core f u) L

theorem germ_line_center :
    onCenter f (germ u (cl L)) = cl (centerLine u L) :=
  (germ_center u _).trans (pull_cl (core f u) L)

theorem eligible_iff :
    germ u (cl L) ∈ eligible f ↔ unitaryLine (centerLine u L) := by
  change onCenter f (germ u (cl L)) ∈ PhaseRange T ↔ _
  rw [germ_line_center,unitary_iff]

def input (a : unitaryLine (centerLine u L)) : eligible f :=
  ⟨germ u (cl L),(eligible_iff u L).mpr a⟩

namespace ExtensionLine
variable (a : ExtensionLine f (cl (centerLine u L)))

def domain : Opens R.space := U ⊓ a.V

theorem inside : base f ⊆ (domain u L a : Set R.space) :=
  Set.subset_inter u a.contains

def comparison : Inv (R.restrict (domain u L a)) :=
  difference (back (nest (R:=R) (U:=U ⊓ a.V) inf_le_left) L)
    (back (nest (R:=R) (U:=U ⊓ a.V) inf_le_right) a.L)

theorem formula :
    germ (inside u L a) (cl (comparison u L a)) =
      germ u (cl L) - germ a.contains (cl a.L) := by
  unfold comparison
  rw [cl_difference,← pull_cl (nest (R:=R) (U:=U ⊓ a.V) inf_le_left) L,
    ← pull_cl (nest (R:=R) (U:=U ⊓ a.V) inf_le_right) a.L,map_sub,germ_shrink,germ_shrink]

theorem center_iso :
    Nonempty ((centerLine (inside u L a) (comparison u L a)).val ≅ (neutral T).val) := by
  apply (trivial _).mp
  rw [← germ_line_center,formula,map_sub,germ_line_center,germ_line_center]
  exact sub_eq_zero.mpr a.same.symm

end ExtensionLine
end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
