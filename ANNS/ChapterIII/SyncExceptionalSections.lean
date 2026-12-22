module

public import ANNS.ChapterIII.SyncExceptionalCoordinates

/-! # ANNS III.2.71–72. Reading both defining ideals and the sharp power in a single chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion


open LocalBlowups
variable {R S T G J L M N P Q : LocRingSpC} {Z K : Set R.space}
    {π : T ⟶ R} {σ : S ⟶ R} {i : G ⟶ R} {q : J ⟶ G} {p : N ⟶ J} {r : M ⟶ N}
    {a : OrderedBlowups π Z} {U : Opens R.space} {t : ℚ} {l : List ℚ}
    {B C E : LowerSet ℚ}
open ANNS.ChapterII.SheafModules LocalCoordinates Principal Fractions Twist
open ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open scoped nonZeroDivisors
variable {A : DefiningIdeal R} {x : R.space} {n : ℕ} {D : Opens (H n)}

namespace ReducedExceptional.Coordinates

variable (c : Coordinates A x) {W : Opens (model c.chart.V).space}

theorem full_sections (w : W ≤ c.region) :
    (extendIdeal c.chart.i A).onOpen W =
      Ideal.span {powers c.chart.center c.axes c.order W} :=
  on_open c.generates w

theorem reduced_sections (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    (w : W ≤ c.region) :
    (extendIdeal c.chart.i (radical A)).onOpen W =
      Ideal.span {once c.chart.center c.axes W} := by
  rw [radical_open h f]
  exact once_on_open c.pos c.generates w

theorem radical_sections (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    (w : W ≤ c.region) :
    (extendIdeal c.chart.i (radical A)).onOpen W =
      ((extendIdeal c.chart.i A).onOpen W).radical := by
  rw [radical_open h f]
  exact sections_radical c.pos c.generates w

theorem power_iff (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    (w : W ≤ c.region) (m : ℕ) :
    (extendIdeal c.chart.i (radical A)).onOpen W ^ m ≤
      (extendIdeal c.chart.i A).onOpen W ↔
      (meeting c.chart.center c.axes W).sup c.order ≤ m := by
  rw [radical_open h f]
  exact section_bound c.pos c.generates w m

theorem sharp_power (w : W ≤ c.region) (y : c.chart.center ∈ W) :
    IsLeast {m : ℕ | ((extendIdeal c.chart.i A).onOpen W).radical ^ m ≤
      (extendIdeal c.chart.i A).onOpen W} (c.axes.sup c.order) :=
  ⟨(section_bound_at_center c.pos c.generates w y _).mpr le_rfl,
    fun m v => (section_bound_at_center c.pos c.generates w y m).mp v⟩

end ReducedExceptional.Coordinates

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
