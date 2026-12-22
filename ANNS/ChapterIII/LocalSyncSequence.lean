module

public import ANNS.ChapterIII.LocalSyncRetained

/-! # III.2.72. Witnesses of agreement on a single exhaustion -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests

open CategoryTheory TopologicalSpace AlgebraicGeometry Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open Modification IdentityGluing OpenRestriction Reduction Cartier Cartier.Pullback
open StrictBlowup.Descent
open scoped Classical
attribute [local instance] OpenLift.incl_open Chart.opened

open Marked Marked.Synchronization
attribute [local instance] Square.immersion
variable {R S T L G N Q P B : LocRingSpC} {n m k l : ℕ}
  {π : T ⟶ R} {ρ : L ⟶ S} {i : G ⟶ R} {j : G ⟶ S}
  {r : Route π k} {s : Route ρ l} {a : Pairs R S}

/-- The same sequence of opens works for all the comparisons in a run. -/
theorem compact_opens (h : IsComplexSpace R) :
    ∃ V : ℕ → Opens R.space, Monotone V ∧
      (∀ i, IsCompact (closure (V i : Set R.space))) ∧
      (∀ K : Set R.space, IsCompact K → ∀ᶠ i in atTop, K ⊆ V i) := by
  let _ := h.countable
  let _ := h.hausdorff
  let _ := remark_2_30 h
  let K := CompactExhaustion.choice R.space
  let V : ℕ → Opens R.space := fun i => ⟨interior (K i),isOpen_interior⟩
  have b : Monotone V := fun _ _ e => interior_mono (K.subset e)
  refine ⟨V,b,fun i => (K.isCompact i).of_isClosed_subset isClosed_closure
    (closure_minimal interior_subset (K.isCompact i).isClosed),fun L k => ?_⟩
  obtain ⟨m,t⟩ := K.exists_superset_of_isCompact k
  exact (eventually_ge_atTop (m+1)).mono fun _ e =>
    (t.trans (K.subset_interior_succ m)).trans (b e)

/-- No subsequence or exceptional compact set is discarded. -/
def Sequence.Nested (z : FiniteTests.Sequence R) : Prop :=
  ∀ ⦃m n : ℕ⦄, m ≤ n → (z.atIndex m).Included (z.atIndex n)

theorem Sequence.Nested.data {z : FiniteTests.Sequence R} (a : z.Nested) :
    Nonempty z.LimitData := by
  refine ⟨⟨id,strictMono_id,z.atIndex,z.good,?_,fun e => a e,fun _ _ e => a e⟩⟩
  intro x
  obtain ⟨n,t⟩ := (z.eventually_covers _ (isCompact_singleton (x := x))).exists
  exact ⟨n,t (mem_singleton _)⟩

theorem Sequence.Nested.recurrence {z : FiniteTests.Sequence R} (a : z.Nested)
    (x : R.space) (f : ℕ → ℕ) (hf : StrictMono f) :
    ∃ U : Opens R.space, x ∈ U ∧
      ∀ N : ℕ, ∃ m n, N ≤ m ∧ m < n ∧ ¬ z.Disagree U (f m) (f n) := by
  obtain ⟨i,t⟩ := (z.eventually_covers _ (isCompact_singleton (x := x))).exists
  refine ⟨(z.atIndex i).region,t (mem_singleton _),fun N => ?_⟩
  let m := max i N
  have w := a (hf.monotone (Nat.le_succ m))
  have u := (a ((le_max_left i N).trans (hf.id_le m))).region
  obtain ⟨e,p,q⟩ := (included_iff_lifts (z.good _) (z.good _)).mp w
  refine ⟨m,m+1,le_max_right _ _,Nat.lt_succ_self _,?_⟩
  rintro (⟨y,b,h,l⟩|⟨y,b,h,l⟩)
  · exact l (p y (e (u b)) h)
  exact l (q y (u b) h)

theorem sequence_from_log (v : LogModification (singularIdeal R) π) :
    ∃ z : FiniteTests.Sequence R, z.Nested ∧ Restricts π z.atIndex := by
  obtain ⟨V,b,c,t⟩ := compact_opens v.modification.target
  have one (n : ℕ) : ∃ C : LocalBlowups.Chart (singular R), C.region = V n ∧ Good C ∧
      Nonempty (Square C.incl C.proj π) := by
    let i := inclusion R (V n)
    obtain ⟨P,q,⟨D⟩⟩ := inverse_image i π
    have k : IsCompact (closure (range i.val.base)) := by rw [OpenLift.incl_range]; exact c n
    have m := v.on_square D k
    rw [singular_ideal_pull] at m
    exact ⟨⟨_,P,i,q,inferInstance,chart_of_log i m⟩,SetLike.ext' (OpenLift.incl_range R _),m,⟨D⟩⟩
  choose C e g q using one
  have cov (K : Set R.space) (k : IsCompact K) :
      ∀ᶠ n in atTop, K ⊆ (C n).region := (t _ k).mono fun i h => by rw [e]; exact h
  refine ⟨⟨C,g,cov⟩,?_,q⟩
  intro i j h
  obtain ⟨D⟩ := q i
  obtain ⟨E⟩ := q j
  exact included_on D E (by rw [e,e]; exact b h) D D

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
