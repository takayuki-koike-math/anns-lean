module

public import Oka.CurveJumpLocus

/-! Finite families: base change at every point, positive cohomology zero, and an actual free trivialisation of the ordinary pushforward. -/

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
variable (ht : FiniteOver f)


omit [T1Space Y] [LocallyCompactSpace X] [SecondCountableTopology X] in
include ht in
theorem zero_higher (p : Y) :
    size c (Parameter.image u M (q+1)) p = 0 ∧ excess c u M (q+1) p = 0 := by
  apply size_zero c (V := ⊤) _ trivial
  intro W _ t
  have e := (IsZero.iff_id_eq_zero _).mp (higher_zero u.σ ht q M)
  exact congrArg (fun α => action α W t) e

include ht a h hf hM

theorem finite_base_change (p : Y) : BijectiveAt c u M q a p :=
  (excess_iff c u M q a h hf hM p).mp (zero_higher c u M q ht p).2

theorem finite_regular_point (p : Y) :
    p ∉ exceptional c u M a :=
  fun ⟨i,hi⟩ => hi (finite_base_change c u M i a h hf hM ht p)

theorem finite_higher (p : Y) : numbers c u M (q+1) p = 0 :=
  ((numbers_eq_iff c u M (q+1) a h hf hM p).mpr
    (finite_base_change c u M (q+1) a h hf hM ht p)).trans (zero_higher c u M q ht p).1

theorem finite_constant [PreconnectedSpace Y] (p y : Y) :
    numbers c u M q y = numbers c u M q p := by
  have he (x : Y) := (regular_point c u M a h hf hM
    (finite_regular_point c u M a h hf hM ht x) q).1
  rw [he y,he p,generic_constant c u M q a hf hM y p]

theorem finite_trivialization (p : Y) :
    ∃ U : Opens Y, p ∈ U ∧ ∃ (J : Type) (_ : Fintype J),
      Fintype.card J = numbers c u M 0 p ∧
        Nonempty ((push u.σ M).over U ≅ SheafOfModules.free (R := B.R.over U) J) := by
  have he := (regular_point c u M a h hf hM (finite_regular_point c u M a h hf hM ht p) 0).2.1
  obtain ⟨U,hu,J,fJ,hJ,⟨e⟩⟩ := FreeNear.trivial he
  exact ⟨U,hu,J,fJ,hJ,⟨((SheafOfModules.overFunctor B.R U).mapIso
    (zeroth u.σ M)).symm ≪≫ e⟩⟩

end Oka.Grauert.Curve
