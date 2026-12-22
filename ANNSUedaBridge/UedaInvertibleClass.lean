module

public import ANNSUedaBridge.UnitaryGermEquivalence

/-! # ANNS IV.6.4–5. The Ueda invertible sheaf as an additive construction on germs. -/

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

/-- A line on the germ is admissible when its restriction to the center is unitary flat. -/
def eligible (f : T ⟶ R) : AddSubgroup (Germ f) := (PhaseRange T).comap (onCenter f)

def traceToPhase (f : T ⟶ R) : eligible f →+ PhaseRange T where
  toFun p := ⟨onCenter f p.val,p.property⟩
  map_zero' := Subtype.ext (map_zero (onCenter f))
  map_add' _ _ := Subtype.ext (map_add (onCenter f) _ _)

def extend : PhaseRange T →+ Germ f :=
  (flatGerms f).subtype.comp (flatEquiv h i).symm.toAddMonoidHom

include h i

theorem extend_flat (p : PhaseRange T) : extend h i p ∈ flatGerms f :=
  ((flatEquiv h i).symm p).property

theorem extend_restrict (p : PhaseRange T) : onCenter f (extend h i p) = p.val :=
  congrArg Subtype.val ((flatEquiv h i).apply_symm_apply p)

theorem extend_of_lift (p : PhaseRange T) (a : Lift f p.val) :
    extend h i p = a.value := by
  have t : (flatEquiv h i).symm p = ⟨a.value,a.flat_value⟩ :=
    (flatEquiv h i).symm_apply_eq.mpr (Subtype.ext a.center.symm)
  exact congrArg Subtype.val t

/-- IV.6.5. Subtraction is tensor product with the dual. -/
def definition_6_5 : eligible f →+ Germ f :=
  (eligible f).subtype - (extend h i).comp (traceToPhase f)

theorem comparison_formula (p : eligible f) :
    definition_6_5 h i p = p.val - extend h i (traceToPhase f p) := rfl

theorem center_trivial (p : eligible f) : onCenter f (definition_6_5 h i p) = 0 := by
  rw [comparison_formula,map_sub,extend_restrict,sub_eq_zero]
  rfl

theorem independent (p : eligible f) (a : Lift f (onCenter f p.val)) :
    definition_6_5 h i p = p.val - a.value := by
  rw [comparison_formula,extend_of_lift h i (traceToPhase f p) a]

theorem trivial_iff (p : eligible f) :
    definition_6_5 h i p = 0 ↔ p.val ∈ flatGerms f := by
  constructor
  · intro y
    rw [comparison_formula,sub_eq_zero] at y
    exact y.symm ▸ extend_flat h i _
  intro u
  obtain ⟨a,j⟩ := flat_iff.mp u
  rw [independent h i p a,j,sub_self]

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
