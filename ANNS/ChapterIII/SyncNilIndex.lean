module

public import ANNS.ChapterIII.SyncExponentLocus

/-! # ANNS III.2.71–72. The upper semicontinuous exponent of a closed complex subspace -/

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
open ANNS.ChapterIII.Coherence OpenRestriction Crossings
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

/-- Least nonnegative m with (radical A)ᵐ ⊆ A in the stalk. It is zero
off the closed subspace, and one on a nonempty reduced germ. -/
def index (h : IsComplexSpace R) (A : DefiningIdeal R) (x : R.space) : ℕ :=
  Nat.find (bound_some h A x)

theorem index_le (h : IsComplexSpace R) (A : DefiningIdeal R) (x : R.space) (m : ℕ) :
    index h A x ≤ m ↔ BoundAt A x m :=
  ⟨fun b => BoundAt.mono (Nat.find_spec (bound_some h A x)) b,
    Nat.find_min' (bound_some h A x)⟩

theorem index_zero (h : IsComplexSpace R) (A : DefiningIdeal R) (x : R.space) :
    index h A x = 0 ↔ x ∉ A.support := by
  rw [← Nat.le_zero,index_le,bound_zero]

theorem index_one (h : IsComplexSpace R) (a : x ∈ A.support) :
    index h A x = 1 ↔ (A.atPoint x).IsRadical := by
  have hp : 1 ≤ index h A x := Nat.pos_of_ne_zero (mt (index_zero h A x).mp (not_not.mpr a))
  rw [le_antisymm_iff,and_iff_left hp,index_le,BoundAt,pow_one,← Ideal.radical_eq_iff,
    le_antisymm_iff,and_iff_left Ideal.le_radical]

theorem Coordinates.index_eq (c : Coordinates A x) (h : IsComplexSpace R) :
    index h A x = c.axes.sup c.order := by
  apply le_antisymm
  · exact (index_le _ _ _ _).mpr ((c.exponent _).mpr le_rfl)
  exact (c.exponent _).mp ((index_le _ _ _ _).mp le_rfl)

theorem index_near (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    (x : R.space) : ∀ᶠ y in 𝓝 x, index h A y ≤ index h A x :=
  (bound_near h f ((index_le h A x _).mp le_rfl)).mono
    fun y b => (index_le h A y _).mpr b

theorem analytic_high (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    (m : ℕ) : AnalyticSubset R {x | m < index h A x} := by
  simp only [← not_le,index_le]
  exact excess_analytic h f m

theorem excess_locallyFinite (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule) :
    LocallyFinite (excess A) := by
  intro x
  refine ⟨{y | index h A y ≤ index h A x},index_near h f x,
    (Set.finite_Iio (index h A x)).subset ?_⟩
  rintro m ⟨y,hy,b⟩
  exact lt_of_not_ge fun g => hy ((index_le h A y m).mp (le_trans b g))

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
