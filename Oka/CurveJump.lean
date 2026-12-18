module

public import Oka.CurveBaseChange
public import Oka.CurveIndex
public import Oka.ParameterZeroth
public import Oka.CurveTrivialization

/-! Two adjacent torsion spaces account for every jump in the cohomology of a fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening Cartan Serre Parameter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (h : ∀ p, Regular u M (c.parameter p))
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (hf : ProperSupport f M) (hM : Coherent R M)


abbrev genericNumber (p : Y) := rank c (Parameter.image u M q) p

abbrev excess (p : Y) := defect c (Parameter.image u M q) p

omit [T1Space Y] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
include h in
theorem injective_zero (p : Y) : Function.Injective (mult c (Parameter.image u M 0) p) := by
  have := zeroth_regular u M _ (h p)
  exact ComplexStalk.injective c.atlas.scalars _ p

omit [T1Space Y] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
include h in
theorem excess_zero (p : Y) : excess c u M 0 p = 0 :=
  defect_zero c (injective_zero c u M h p)

include a hf hM

omit [T1Space Y] in
theorem generic_locally_constant : IsLocallyConstant (genericNumber c u M q) :=
  rank_locally_constant c (coherent c u M q a hf hM)

omit [T1Space Y] in
theorem generic_constant [PreconnectedSpace Y] (p y : Y) :
    genericNumber c u M q p = genericNumber c u M q y :=
  (generic_locally_constant c u M q a hf hM).apply_eq_of_preconnectedSpace p y

include h

theorem jump_formula (p : Y) :
    numbers c u M q p = genericNumber c u M q p + excess c u M q p +
      excess c u M (q+1) p := by
  rw [numbers_eq c u M q a h hf hM p,size_eq_rank_add_defect c (coherent c u M q a hf hM) p]

theorem excess_iff (p : Y) :
    excess c u M (q+1) p = 0 ↔ BijectiveAt c u M q a p :=
  (defect_eq_zero_iff c (coherent c u M (q+1) a hf hM) p).trans
    (bijective_iff c u M q a h p).symm

omit [T1Space Y] h in
theorem excess_iff_free (p : Y) :
    excess c u M q p = 0 ↔ FreeNear (Parameter.image u M q) p (genericNumber c u M q p) := by
  have hc := coherent c u M q a hf hM
  constructor
  · intro e
    have he := size_eq_rank_add_defect c hc p
    rw [show defect c (Parameter.image u M q) p = 0 from e,Nat.add_zero] at he
    unfold genericNumber
    rw [← he]
    exact free_of_injective c hc ((defect_eq_zero_iff c hc p).mp e)
  exact fun ht => defect_zero c (injective_of_free c ht)

theorem minimum_iff (p : Y) :
    numbers c u M q p = genericNumber c u M q p ↔
      FreeNear (Parameter.image u M q) p (genericNumber c u M q p) ∧
        BijectiveAt c u M q a p := by
  rw [jump_formula c u M q a h hf hM p,add_assoc,Nat.add_eq_left,Nat.add_eq_zero_iff,
    excess_iff c u M q a h hf hM,excess_iff_free c u M q a hf hM]

omit [T1Space Y] in
theorem free_zero (p : Y) :
    FreeNear (Parameter.image u M 0) p (genericNumber c u M 0 p) :=
  (excess_iff_free c u M 0 a hf hM p).mp (excess_zero c u M h p)

end Oka.Grauert.Curve
