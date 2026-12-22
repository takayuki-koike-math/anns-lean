module

public import ANNS.ChapterIII.SyncReducedExceptional

/-! # ANNS III.2.71–72. The least exponent in a chart is intrinsic to the thickened hypersurface -/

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

/-- This condition only uses the defining ideal in the local ring of
the ambient space. In particular it is independent of coordinates. -/
def BoundAt (A : DefiningIdeal R) (x : R.space) (m : ℕ) : Prop :=
  (A.atPoint x).radical ^ m ≤ A.atPoint x

theorem bound_open (A : DefiningIdeal R) (i : G ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (y : G.space) (m : ℕ) :
    BoundAt (extendIdeal i A) y m ↔ BoundAt A (i.val.base y) m := by
  have b : Function.Bijective (Pullback.sharp i y) := (openStalk i y).bijective
  have e : RingHom.ker (Pullback.sharp i y) ≤ A.atPoint (i.val.base y) :=
    ((RingHom.injective_iff_ker_eq_bot _).mp b.1).le.trans bot_le
  unfold BoundAt
  rw [extended_stalk,← Ideal.map_radical_of_surjective b.2 e,← Ideal.map_pow,
    Ideal.map_le_iff_le_comap,Ideal.comap_map_of_bijective _ b]

theorem BoundAt.mono {m k : ℕ} (b : BoundAt A x m) (e : m ≤ k) : BoundAt A x k :=
  le_trans (Ideal.pow_le_pow_right e) b

theorem bound_off (b : x ∉ A.support) (m : ℕ) : BoundAt A x m := by
  rw [BoundAt,A.off_support b]
  exact le_top

theorem bound_zero (A : DefiningIdeal R) (x : R.space) :
    BoundAt A x 0 ↔ x ∉ A.support := by
  rw [BoundAt,pow_zero,Ideal.one_eq_top,top_le_iff,DefiningIdeal.mem_support,not_ne_iff]

namespace Coordinates

variable (c : Coordinates A x)

theorem local_exponent (q : c.chart.V) (hq : q ∈ c.region) (m : ℕ) :
    BoundAt A (c.chart.i.val.base q) m ↔ (through c.chart.center q c.axes).sup c.order ≤ m := by
  rw [← bound_open,BoundAt,← radical_stalk]
  exact stalk_bound c.pos c.generates q hq m

theorem exponent (m : ℕ) :
    BoundAt A x m ↔ c.axes.sup c.order ≤ m := by
  have z := c.local_exponent _ c.mem m
  rwa [c.chart.atCenter,through_self] at z

theorem independent (e : Coordinates A x) : c.axes.sup c.order = e.axes.sup e.order :=
  le_antisymm ((c.exponent _).mp ((e.exponent _).mpr le_rfl))
    ((e.exponent _).mp ((c.exponent _).mpr le_rfl))

end Coordinates

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
