module

public import ANNSUedaBridge.UedaComparisonGlobal

/-! # ANNS IV.6.4–5. The comparison bundle for a global representative and equation (301). -/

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
variable (L : Inv R) (h : IsComplexSpace T) (i : Injective f.val.base)

abbrev centerClass (f : T ⟶ R) (L : Inv R) := cl (back f L)

def globalInput (t : unitaryLine (back f L)) : eligible f :=
  ⟨full f (cl L),(full_eligible L).mpr t⟩

namespace ExtensionLine
variable (a : ExtensionLine f (centerClass f L))

def tensorDual : Inv (R.restrict a.V) :=
  difference (back (R.inclusion a.V) L) a.L

theorem tensor_class :
    cl (tensorDual L a) = pull (R.inclusion a.V) (cl L) - cl a.L := by
  rw [tensorDual,cl_difference,pull_cl]

theorem tensor_center :
    Nonempty ((back (core f a.contains) (tensorDual L a)).val ≅ (neutral T).val) := by
  apply (trivial _).mp
  rw [← pull_cl,tensor_class,map_sub,← pull_comp,core_comp,pull_cl,pull_cl,a.same]
  exact sub_self _

theorem from_full (w : base f ⊆ (V : Set R.space)) (p : Pic R) :
    germ w (pull (R.inclusion V) p) = full f p := by
  rw [← nest_comp (R:=R) (V:=⊤) (le_top : V ≤ ⊤),pull_comp,germ_shrink]
  rfl

variable [CompactSpace T.space] [T3Space R.space]
include h i
theorem formula_301 (t : unitaryLine (back f L)) :
    germ a.contains (cl (tensorDual L a)) = definition_6_5 h i (globalInput L t) := by
  have e : onCenter f (globalInput L t).val = centerClass f L :=
    (full_center (cl L)).trans (pull_cl f L)
  rw [tensor_class,map_sub,from_full,comparison_of h i (globalInput L t) e a,comparison_formula]
  rfl

end ExtensionLine
end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
