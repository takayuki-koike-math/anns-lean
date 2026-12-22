module

public import ANNS.ChapterIII.CurveDoublePoint
public import ANNS.ChapterIII.KodairaEmbeddingTheorem

/-! # ANNS III.2.177. Degree at least 2g+1 gives a projective embedding -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.NonnegativeCohomology
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

attribute [local instance] carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]
open Cartier Cartier.Twist Principal KodairaEmbedding
variable (L : HolBundle.Object A 1)

omit [CompactSpace X] [ConnectedSpace X] in
theorem double_support (x y : X) : (atTwo b x y).support ⊆ ({x,y} : Set X) := by
  intro z hz
  by_contra h
  have h₁ : (show X from z) ≠ x := fun e => h (Or.inl e)
  have h₂ : (show X from z) ≠ y := fun e => h (Or.inr e)
  apply hz
  rw [atTwo_stalk b x y z,A.pointIdeal_stalk_off h₁,A.pointIdeal_stalk_off h₂]
  simp

theorem interpolation_high (h : 2 * (genus A : ℤ) < algebraicDegree b (Line.cl L)) :
    Interpolates L where
  pair := by
    intro x y U T hne e f hx hy
    refine formula_191_pair (atTwo b x y) L hne e f hx hy (double_support b x y) ?_ ?_
      (double_zero b L x y h)
    · rw [atTwo_stalk,A.pointIdeal_stalk_off hne,A.pointIdeal_stalk]
      simp [maximal]
    rw [atTwo_stalk,A.pointIdeal_stalk_off hne.symm,A.pointIdeal_stalk]
    simp [maximal]
  jet := by
    intro x T e hx
    refine formula_191_jet (atTwo b x x) L e hx ?_ ?_ (double_zero b L x x h)
    · simpa using double_support b x x
    rw [atTwo_stalk,A.pointIdeal_stalk,pow_two]

theorem very_ample_high (h : 2 * (genus A : ℤ) < algebraicDegree b (Line.cl L)) :
    VeryAmple L :=
  veryAmple_of_interpolation (interpolation_high b L h)

theorem power_degree (m : ℕ) :
    algebraicDegree b (Line.cl (Line.power L m)) =
      (m : ℤ) * algebraicDegree b (Line.cl L) := by
  rw [Line.power_class,map_nsmul,nsmul_eq_mul]

theorem positive_of_degree (h : 0 < algebraicDegree b (Line.cl L)) :
    ∃ g : L.data.Metric,g.IsPositive := by
  apply positive_of_veryAmple_power L (m:=2 * genus A + 1) (Nat.succ_pos _)
  apply very_ample_high b
  rw [power_degree]
  push_cast
  exact lt_of_lt_of_le (lt_add_one _) (le_mul_of_one_le_right (by positivity) (by omega))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex
