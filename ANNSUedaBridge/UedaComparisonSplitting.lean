module

public import ANNSUedaBridge.UedaComparisonTheorem

/-! # ANNS IV.6.4–5. Canonical splitting into a comparison class and a flat class. -/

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
variable [CompactSpace T.space] [T3Space R.space] (h : IsComplexSpace T)
    (i : Injective f.val.base)

def normalPart : eligible f →+ (onCenter f).ker :=
  (definition_6_5 h i).codRestrict (onCenter f).ker (center_trivial h i)

def assemble (q : (onCenter f).ker × PhaseRange T) : eligible f :=
  ⟨q.1.val + extend h i q.2,by
    change onCenter f _ ∈ PhaseRange T
    rw [map_add,extend_restrict,show onCenter f q.1.val = 0 from q.1.property,zero_add]
    exact q.2.property⟩

include h i

theorem trace_assemble (q : (onCenter f).ker × PhaseRange T) :
    traceToPhase f (assemble h i q) = q.2 := by
  apply Subtype.ext
  change onCenter f (q.1.val + extend h i q.2) = q.2.val
  rw [map_add,extend_restrict,show onCenter f q.1.val = 0 from q.1.property,zero_add]

def decomposition : eligible f ≃+ (onCenter f).ker × PhaseRange T where
  toFun p := (normalPart h i p,traceToPhase f p)
  invFun := assemble h i
  left_inv p := Subtype.ext (sub_add_cancel _ _)
  right_inv q := by
    refine Prod.ext (Subtype.ext ?_) (trace_assemble h i q)
    change definition_6_5 h i (assemble h i q) = q.1.val
    rw [comparison_formula,trace_assemble]
    exact add_sub_cancel_right _ _
  map_add' p q := Prod.ext (map_add (normalPart h i) p q) (map_add (traceToPhase f) p q)

theorem decomposition_fst (p : eligible f) :
    (decomposition h i p).1.val = definition_6_5 h i p := rfl

theorem comparison_eq (p q : eligible f) :
    definition_6_5 h i p = definition_6_5 h i q ↔ p.val - q.val ∈ flatGerms f := by
  rw [← sub_eq_zero,← map_sub,trivial_iff]
  rfl

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
