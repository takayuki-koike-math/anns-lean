module

public import ANNS.ChapterIII.PlaneCurveEquation

/-! # ANNS Exercise III.3. Unit-valued transition functions on intersections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

open QuotientCoherence (germAt)
open LocalEquation Fractions Principal Along
open scoped nonZeroDivisors
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}
namespace Equation
variable (f : Equation d)

abbrev dualFrame (i : Ind) : Descent.Frame hyperplane.sheaf (windows i) :=
  hyperplane.data.frames.line.frame (pivot i)

abbrev unit (a : T ≤ windows i) (b : T ≤ windows j) : (Sections R.space T)ˣ :=
  Descent.Frame.trans (dualFrame i) (dualFrame j) a b

theorem unit_value (a : T ≤ windows i) (b : T ≤ windows j) (y : T) :
    R.value y (unit a b).val = (hyperplane.data.transition (pivot i) (pivot j) y.val).val 0 0 := by
  let c := hyperplane.data.frames.line
  have e := congrArg (fun w => (unitSection R.space.toRingedSpace T w).toMul.val)
    (c.edge_a (pivot i) (pivot j) a b)
  have et : c.atlas.g (pivot i) (pivot j) a b = (unit a b).val := e
  rw [← et]
  exact (Atlas.value _ _).trans (HolBundle.Line.cech_transition hyperplane (pivot i) (pivot j) a b y)

theorem transition (a : T ≤ windows i) (b : T ≤ windows j) :
    cut a (f.localValue i) = (unit a b ^ d).val * cut b (f.localValue j) := by
  apply Subtype.ext
  funext y
  refine (Atlas.value (A:=standard 2) _ y).symm.trans (Eq.trans ?_ (Atlas.value (A:=standard 2) _ y))
  rw [map_mul,Units.val_pow_eq_pow_val,map_pow,unit_value,Atlas.value,Atlas.value]
  exact f.coeff_change (a y.property) (b y.property)

theorem local_assoc (a : x ∈ windows i) (b : x ∈ windows j) :
    Associated (germAt R a (f.localValue i)) (germAt R b (f.localValue j)) := by
  let V := windows i ⊓ windows j
  have v : x ∈ V := ⟨a,b⟩
  have l : V ≤ windows i := inf_le_left
  have r : V ≤ windows j := inf_le_right
  have he := congrArg (germAt R v) (f.transition l r)
  rw [map_mul,germ_cut,germ_cut] at he
  rw [he]
  exact associated_unit_mul_left _ _ (IsUnit.map _ (Units.isUnit _))

end Equation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
