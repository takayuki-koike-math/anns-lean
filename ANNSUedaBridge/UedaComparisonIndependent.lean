module

public import ANNSUedaBridge.UedaComparisonLine

/-! # ANNS IV.6.4–5. The class of the tensor quotient is independent of the extension and the representative. -/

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
variable [CompactSpace T.space] [T3Space R.space]
    (h : IsComplexSpace T) (i : Injective f.val.base)
include h i

theorem comparison_of (p : eligible f) (e : onCenter f p.val = l)
    (a : ExtensionLine f l) :
    germ a.contains (cl a.L) = extend h i (traceToPhase f p) := by
  subst l
  exact a.value.symm.trans (extend_of_lift h i (traceToPhase f p) a.asLift).symm

theorem sheaf_formula (t : unitaryLine (centerLine u L))
    (a : ExtensionLine f (cl (centerLine u L))) :
    germ (ExtensionLine.inside u L a) (cl (ExtensionLine.comparison u L a)) =
      definition_6_5 h i (input u L t) := by
  rw [ExtensionLine.formula,comparison_formula,comparison_of h i (input u L t)
    (germ_line_center u L) a]
  rfl

theorem sheaf_independent (t : unitaryLine (centerLine u L))
    (v : base f ⊆ (V : Set R.space)) (M : Inv (R.restrict V))
    (s : unitaryLine (centerLine v M)) (eq : germ u (cl L) = germ v (cl M))
    (a : ExtensionLine f (cl (centerLine u L))) (b : ExtensionLine f (cl (centerLine v M))) :
    ∃ (W : Opens R.space) (_ : base f ⊆ (W : Set R.space))
        (j : W ≤ ExtensionLine.domain u L a) (k : W ≤ ExtensionLine.domain v M b),
      Nonempty ((back (nest j) (ExtensionLine.comparison u L a)).val ≅
        (back (nest k) (ExtensionLine.comparison v M b)).val) := by
  apply (germ_iso (ExtensionLine.inside u L a) (ExtensionLine.inside v M b) _ _).mp
  exact (sheaf_formula u L h i t a).trans ((congrArg (definition_6_5 h i)
    (show input u L t = input v M s from Subtype.ext eq)).trans (sheaf_formula v M h i s b).symm)

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
