module

public import ANNS.ChapterIII.SyncNilIndex

/-! # ANNS III.2.71–72. Optimal uniform power on a neighborhood of a compact set -/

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

def BoundOn (A : DefiningIdeal R) (K : Set R.space) (m : ℕ) : Prop :=
  ∀ x ∈ K, BoundAt A x m

theorem BoundOn.subset {L : Set R.space} {m : ℕ} (b : BoundOn A K m) (e : L ⊆ K) :
    BoundOn A L m := fun x hx => b x (e hx)

theorem BoundOn.mono {k m : ℕ} (b : BoundOn A K m) (e : m ≤ k) : BoundOn A K k :=
  fun x hx => (b x hx).mono e

theorem bound_on_iff (A : DefiningIdeal R) (K : Set R.space) (m : ℕ) :
    BoundOn A K m ↔ K ⊆ (excess A m)ᶜ :=
  ⟨fun b x hx e => e (b x hx),fun b _ hx => not_not.mp (b hx)⟩

theorem compact_bound (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    (c : IsCompact K) : ∃ m, BoundOn A K m := by
  obtain ⟨n,v⟩ := ((excess_locallyFinite h f).finite_nonempty_inter_compact c).bddAbove
  refine ⟨n+1,fun x hx => ?_⟩
  exact by_contra fun e => (Nat.not_succ_le_self n) (v (show n+1 ∈
    {i | (excess A i ∩ K).Nonempty} from ⟨x,e,hx⟩))

def compactIndex (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    (c : IsCompact K) : ℕ :=
  Nat.find (compact_bound h f c)

theorem compactIndex_le (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    (c : IsCompact K) (m : ℕ) : compactIndex h f c ≤ m ↔ BoundOn A K m :=
  ⟨fun b => BoundOn.mono (Nat.find_spec (compact_bound h f c)) b,
    Nat.find_min' (compact_bound h f c)⟩

/-- The least power on K works on an open neighborhood, where it is
still least. The statement includes K empty and exponent zero. -/
theorem optimal_window (h : IsComplexSpace R) (f : LocallyFinitelyGenerated A.asModule)
    (c : IsCompact K) :
    ∃ V : Opens R.space, K ⊆ V ∧ ∀ L : Set R.space, K ⊆ L → L ⊆ V →
      ∀ m, BoundOn A L m ↔ compactIndex h f c ≤ m := by
  let n := compactIndex h f c
  let V : Opens R.space := ⟨_,(analytic_closed (excess_analytic h f n)).isOpen_compl⟩
  refine ⟨V,(bound_on_iff _ _ _).mp ((compactIndex_le _ _ _ _).mp le_rfl),?_⟩
  intro L e b m
  exact ⟨fun a => (compactIndex_le h f c m).mpr (a.subset e),
    fun g => ((bound_on_iff A L n).mpr b).mono g⟩

end ReducedExceptional

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
