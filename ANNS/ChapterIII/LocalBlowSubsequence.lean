module

public import ANNS.ChapterIII.LocalBlowDiagonal

/-! # III.2.72. A compactness alternative for independently chosen log maps -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory TopologicalSpace AlgebraicGeometry Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open Modification IdentityGluing OpenRestriction Reduction
open scoped Classical
attribute [local instance] OpenLift.incl_open Chart.opened
variable {R : LocRingSpC} {W : Set R.space} {ι : Type}


namespace FiniteTests.Sequence

variable (s : Sequence R) (u : Ultrafilter ℕ)

/-- A stable full restriction on a prescribed relatively compact open.
The input gives only neighborhoods of individual points. -/
theorem stable_window (a : ∀ x, s.StableAt u x) (V : Opens R.space)
    (k : IsCompact (closure (V : Set R.space))) :
    ∃ B : Chart (singular R), Good B ∧ B.region = V ∧
      ∀ᶠ n in u, B.Included (s.atIndex n) := by
  unfold StableAt at a
  choose F hx he using a
  obtain ⟨J,l⟩ := k.elim_finite_subcover (fun x => ((F x).region : Set R.space))
    (fun x => (F x).region.isOpen) (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  have e : ∀ᶠ n in u, ∀ i ∈ J, (F i).Included (s.atIndex n) :=
    J.eventually_all.mpr fun i _ => he i
  obtain ⟨m,p⟩ := e.exists
  have sub : V ≤ (s.atIndex m).region := by
    intro y hy
    obtain ⟨i,hi,t⟩ := mem_iUnion₂.mp (l (subset_closure hy))
    exact (p i hi).region t
  obtain ⟨B,b,g,j⟩ := cut (s.good m) V sub
  refine ⟨B,b,g,e.mono fun n hn => Chart.included_of_common ?_⟩
  intro y hy
  rw [g] at hy
  obtain ⟨i,hi,t⟩ := mem_iUnion₂.mp (l (subset_closure hy))
  obtain ⟨C,_,c,d⟩ := cut (s.good m) (V ⊓ (F i).region) (inf_le_left.trans sub)
  have r : C.region ≤ B.region := by rw [c,g]; exact inf_le_left
  have z : C.region ≤ (F i).region := by rw [c]; exact inf_le_right
  exact ⟨C,by rw [c]; exact ⟨hy,t⟩,d.of_region j r,
    (d.of_region (p i hi) z).trans (hn i hi)⟩

/-- Keep one subsequence and one increasing family of opens for all compact
sets. The original finite log maps realize the prescribed restrictions on
every subsequent term of that subsequence. -/
structure LimitData (s : Sequence R) where
  f : ℕ → ℕ
  increasing : StrictMono f
  piece : ℕ → Chart (singular R)
  good : ∀ i, Good (piece i)
  covers : Covers piece
  nested : ∀ {i j}, i ≤ j → (piece i).Included (piece j)
  agrees : ∀ i j, i ≤ j → (piece i).Included (s.atIndex (f j))

theorem extract (hu : (u : Filter ℕ) ≤ atTop) (h : IsComplexSpace R)
    (a : ∀ x, s.StableAt u x) : Nonempty (LimitData s) := by
  let _ := h.countable
  let _ := h.hausdorff
  let _ := remark_2_30 h
  let K := CompactExhaustion.choice R.space
  let V : ℕ → Opens R.space := fun i => ⟨interior (K i),isOpen_interior⟩
  have k (i : ℕ) : IsCompact (closure (V i : Set R.space)) :=
    (K.isCompact i).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (K.isCompact i).isClosed)
  choose B b r e using fun i => s.stable_window u a (V i) (k i)
  have step (i m : ℕ) : ∃ j, m < j ∧ (B i).Included (s.atIndex j) :=
    (((eventually_gt_atTop m).filter_mono hu).and (e i)).exists
  choose nextIndex gt inc using step
  let f : ℕ → ℕ := Nat.rec (nextIndex 0 0) (fun i m => nextIndex (i+1) m)
  have ff : StrictMono f := strictMono_nat_of_lt_succ fun i => gt (i+1) (f i)
  have ok (i : ℕ) : (B i).Included (s.atIndex (f i)) := by
    cases i with
    | zero => exact inc 0 0
    | succ i => exact inc (i+1) (f i)
  have nes {i j : ℕ} (p : i ≤ j) : (B i).Included (B j) := by
    obtain ⟨n,t,v⟩ := ((e i).and (e j)).exists
    apply t.of_region v
    rw [r i,r j]
    exact interior_mono (K.subset p)
  refine ⟨⟨f,ff,B,b,?_,nes,fun i j p => (nes p).trans (ok j)⟩⟩
  intro x
  obtain ⟨m,t⟩ := K.exists_superset_of_isCompact (isCompact_singleton (x := x))
  exact ⟨m+1,by rw [r]; exact K.subset_interior_succ m (t (mem_singleton _))⟩

theorem LimitData.compatible {s : Sequence R} (d : LimitData s) : Compatible d.piece :=
  fun i j => ⟨max i j,d.nested (le_max_left _ _),d.nested (le_max_right _ _)⟩

/-- The global map retains an eventual common full restriction with the
original subsequence near every compact set. -/
theorem LimitData.realize {s : Sequence R} (d : LimitData s)
    (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogModification (singularIdeal R) π ∧
      Desingularization π ∧ Restricts π d.piece ∧
      ∀ K : Set R.space, IsCompact K → ∃ i, K ⊆ (d.piece i).region ∧
        ∀ j ≥ i, (d.piece i).Included (s.atIndex (d.f j)) := by
  obtain ⟨G,π,g,p,t⟩ := d.compatible.log_singular h hr d.covers d.good
  refine ⟨G,π,g,p,t,fun K k => ?_⟩
  obtain ⟨i,l⟩ := d.compatible.compact d.covers k
  exact ⟨i,l,d.agrees i⟩

/-- Unconditional alternative for each sequence. The second branch
concerns these choices, and does not disprove global resolution. -/
theorem alternative (h : IsComplexSpace R) :
    Nonempty (LimitData s) ∨
      ∃ x ∈ singular R, ∃ f : ℕ → ℕ, StrictMono f ∧ s.DivergesAt x f := by
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  by_cases a : ∀ x, s.StableAt l x
  · exact Or.inl (s.extract l hl h a)
  obtain ⟨x,p⟩ := not_forall.mp a
  exact Or.inr ⟨x,by_contra fun v => p (s.stable_regular l hl h v),s.diagonal l hl h p⟩

/-- Recover actual compatible choices from recurrent local lifts. -/
theorem extract_of_recurrence (h : IsComplexSpace R)
    (a : ∀ x ∈ singular R, ∀ f : ℕ → ℕ, StrictMono f →
      ∃ U : Opens R.space, x ∈ U ∧
        ∀ N : ℕ, ∃ m n, N ≤ m ∧ m < n ∧ ¬ s.Disagree U (f m) (f n)) :
    Nonempty (LimitData s) := by
  refine (s.alternative h).resolve_right ?_
  rintro ⟨x,hx,f,hf,d⟩
  obtain ⟨U,hU,k⟩ := a x hx f hf
  obtain ⟨N,l⟩ := d U hU
  obtain ⟨m,n,hm,mn,b⟩ := k N
  exact b (l m n hm mn)

end FiniteTests.Sequence
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
