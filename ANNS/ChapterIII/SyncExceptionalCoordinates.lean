module

public import ANNS.ChapterIII.SyncRadicalRestriction

/-! # ANNS III.2.71–72. A common chart for the inverse image and its reduction -/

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

namespace ReducedExceptional

structure Coordinates (A : DefiningIdeal R) (x : R.space) where
  chart : ANNS.ChapterIII.ComplexGeometry.Patch R x
  axes : Finset (Fin chart.dim)
  inhabited : axes.Nonempty
  order : Fin chart.dim → ℕ
  pos : ∀ i ∈ axes, 0 < order i
  region : Opens (model chart.V).space
  mem : chart.center ∈ region
  generates : Generates (extendIdeal chart.i A) (powers chart.center axes order region)

theorem coordinates_iff : Nonempty (Coordinates A x) ↔ Monomial A x := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c.chart,c.axes,c.inhabited,c.order,c.pos,c.region,c.mem,c.generates⟩
  rintro ⟨a,s,w,d,b,V,hv,h⟩
  exact ⟨⟨a,s,w,d,b,V,hv,h⟩⟩

theorem of_principal (h : Principalized A π) {y : T.space} (b : π.val.base y ∈ A.support) :
    Nonempty (Coordinates (extendIdeal π A) y) :=
  coordinates_iff.mpr (h.monomial b)

theorem not_unit (p q : D) (i : Fin n) :
    ¬ IsUnit (axis p q i) ↔ q.val i = p.val i := by
  refine ⟨fun h => by_contra fun ne => h (axis_unit p q i ne),fun h => ?_⟩
  rw [axis_eq p q i h]
  exact (Crossings.prime q i).not_isUnit

namespace Coordinates

variable (c : Coordinates A x)

theorem support (q : c.chart.V) (hq : q ∈ c.region) :
    c.chart.i.val.base q ∈ A.support ↔
      ∃ i ∈ c.axes, q.val i = c.chart.center.val i := by
  change q ∈ c.chart.i.val.base ⁻¹' A.support ↔ _
  rw [← extend_support,← Reduction.radical_support,DefiningIdeal.mem_support,
    radical_generates c.pos c.generates ⟨q,hq⟩,germ_once,ne_eq,Ideal.span_singleton_eq_top,
    IsUnit.prod_iff]
  push Not
  exact exists_congr fun i => and_congr_right fun _ => not_unit _ _ _

theorem adapted : InChart A.support c.chart.i c.chart.center c.axes := by
  filter_upwards [c.region.isOpen.mem_nhds c.mem] with q hq
  exact c.support q hq

theorem once_generates (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule) :
    Generates (extendIdeal c.chart.i (radical A)) (once c.chart.center c.axes c.region) := by
  rw [radical_open h f]
  exact radical_generates c.pos c.generates

end Coordinates

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
