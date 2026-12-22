module

public import ANNS.ChapterIII.SyncAttainedExponent
public import ANNS.ChapterIII.OkaProperImages

/-! # ANNS III.2.71–72. The maximum exponent along a proper fiber and its analytic superlevel sets -/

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
variable {F : DefiningIdeal T} {m : ℕ}

namespace ReducedExceptional

def fiberIndex (h : IsComplexSpace T) (f : LocallyFinitelyGenerated F.asModule)
    (p : IsProperMap π.val.base) (x : R.space) : ℕ :=
  compactIndex h f (p.isCompact_preimage (isCompact_singleton (x := x)))

theorem fiberIndex_le (h : IsComplexSpace T) (f : LocallyFinitelyGenerated F.asModule)
    (p : IsProperMap π.val.base) (x : R.space) (m : ℕ) :
    fiberIndex h f p x ≤ m ↔ ∀ y : T.space, π.val.base y = x → BoundAt F y m :=
  compactIndex_le h f _ m

theorem fiberIndex_attained (h : IsComplexSpace T) (f : LocallyFinitelyGenerated F.asModule)
    (p : IsProperMap π.val.base) (b : x ∈ range π.val.base) :
    ∃ y : T.space, π.val.base y = x ∧ index h F y = fiberIndex h f p x := by
  obtain ⟨y,hy⟩ := b
  exact compact_attained h f (p.isCompact_preimage isCompact_singleton) ⟨y,hy⟩

theorem high_image (h : IsComplexSpace T) (f : LocallyFinitelyGenerated F.asModule)
    (p : IsProperMap π.val.base) (m : ℕ) :
    {x | m < fiberIndex h f p x} = π.val.base '' excess F m := by
  ext x
  rw [mem_ofPred_eq,← not_le,fiberIndex_le]
  constructor
  · intro e
    by_contra g
    exact e fun y hy => by_contra fun t => g ⟨y,t,hy⟩
  rintro ⟨y,t,hy⟩ e
  exact t (e y hy)

theorem fiber_high_analytic (h : IsComplexSpace T) (k : IsComplexSpace R)
    (f : LocallyFinitelyGenerated F.asModule) (p : IsProperMap π.val.base)
    (m : ℕ) : AnalyticSubset R {x | m < fiberIndex h f p x} := by
  rw [high_image]
  have b := excess_analytic h f m
  exact analytic_proper_image π h k b
    (p.comp (analytic_closed b).isClosedEmbedding_subtypeVal.isProperMap)

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
