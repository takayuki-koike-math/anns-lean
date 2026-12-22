module

public import ANNSUedaBridge.UedaComparisonIndependent
public import ANNS.ChapterIII.ClosedComplexSpace
public import ANNS.ChapterIII.ComplexLocalCompact

/-! # ANNS IV.6.4–5. A line defined on the entire representative. Complex and closed analytic centers. -/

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
def full (f : T ⟶ R) : Pic R →+ Germ f :=
  (germ (f:=f) (U:=⊤) (subset_univ _)).comp (pull (R.inclusion ⊤))

theorem full_center (p : Pic R) : onCenter f (full f p) = pull f p := by
  change onCenter f (germ (f:=f) (U:=⊤) _ (pull (R.inclusion ⊤) p)) = _
  rw [germ_center,← pull_comp,core_comp]

theorem full_eligible (L : Inv R) :
    full f (cl L) ∈ eligible f ↔ unitaryLine (back f L) := by
  change onCenter f (full f (cl L)) ∈ PhaseRange T ↔ _
  rw [full_center,pull_cl,unitary_iff]

theorem ambient_regular (r : IsComplexSpace R) : T3Space R.space := by
  let := r.hausdorff
  let := remark_2_30 r
  infer_instance

/-- An extension for the center given by any defining ideal.
In IV.6.5 it is the ideal of the reduced center. -/
theorem closed_extension (r : IsComplexSpace R) (J : DefiningIdeal R)
    (k : IsCompact J.support) (L : Inv J.object) (t : unitaryLine L) :
    Nonempty (ExtensionLine J.inclusionMap (cl L)) := by
  let := ambient_regular r
  let : CompactSpace J.object.space := isCompact_iff_compactSpace.mp k
  exact extension_line J.inclusion_closed.injective ((unitary_iff L).mp t)

theorem closed_unique (r : IsComplexSpace R) (J : DefiningIdeal R) (j : J.IsCoherent)
    (k : IsCompact J.support) {p : Pic J.object} (a b : ExtensionLine J.inclusionMap p) :
    ∃ (W : Opens R.space) (_ : J.support ⊆ (W : Set R.space)) (i : W ≤ a.V) (v : W ≤ b.V),
      Nonempty ((back (nest i) a.L).val ≅ (back (nest v) b.L).val) := by
  let := ambient_regular r
  let : CompactSpace J.object.space := isCompact_iff_compactSpace.mp k
  obtain ⟨W,w,i,v,e⟩ := a.isomorphic (J.closed_space r j.1) J.inclusion_closed.injective b
  exact ⟨W,J.inclusion_range.ge.trans w,i,v,e⟩

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
