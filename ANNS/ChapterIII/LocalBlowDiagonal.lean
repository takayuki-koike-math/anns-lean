module

public import ANNS.ChapterIII.LocalBlowLiftObstruction

/-! # III.2.72. A single subsequence testing all neighborhoods

No finiteness of a family of possible outcomes on any fixed open is assumed.
The neighborhood on which lifts can be found may depend on the subsequence. -/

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

open scoped Topology

namespace FiniteTests

/-- An exhaustive sequence of independent finite log maps. Neither the domains
nor the resolutions are required to be nested. -/
structure Sequence (R : LocRingSpC) where
  atIndex : ℕ → Chart (singular R)
  good : ∀ n, Good (atIndex n)
  eventually_covers : ∀ K : Set R.space, IsCompact K →
    ∀ᶠ n in atTop, K ⊆ (atIndex n).region

theorem sequence_exists (h : IsComplexSpace R) (hr : Reduced R) : Nonempty (Sequence R) := by
  let _ := h.countable
  let _ := h.hausdorff
  let _ := remark_2_30 h
  let K := CompactExhaustion.choice R.space
  obtain ⟨s⟩ := samples_exist h hr
  choose i hi using fun n => s.cofinal (K n) (K.isCompact n)
  refine ⟨⟨fun n => s.chart (i n),fun n => s.good (i n),?_⟩⟩
  intro L k
  obtain ⟨m,p⟩ := K.exists_superset_of_isCompact k
  exact (eventually_ge_atTop m).mono fun n e => p.trans ((K.subset e).trans (hi n))

namespace Sequence
variable (s : Sequence R) (u : Ultrafilter ℕ)

def StableAt (x : R.space) : Prop :=
  ∃ C : Chart (singular R), x ∈ C.region ∧ ∀ᶠ n in u, C.Included (s.atIndex n)

theorem of_stable (h : IsComplexSpace R) (hr : Reduced R) (a : ∀ x, s.StableAt u x) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogModification (singularIdeal R) π ∧
      Desingularization π := by
  unfold StableAt at a
  choose F hF e using a
  have t : Joint F := by
    intro J
    have b : ∀ᶠ n in u, ∀ x ∈ J, (F x).Included (s.atIndex n) :=
      J.eventually_all.mpr fun x _ => e x
    obtain ⟨n,p⟩ := b.exists
    exact ⟨_,s.good n,p⟩
  obtain ⟨P,g,c,b,_⟩ := t.directed (fun x => ⟨x,hF x⟩)
  obtain ⟨G,π,l,d,_⟩ := g.log_singular h hr c b
  exact ⟨G,π,l,d⟩

theorem stable_regular (hu : (u : Filter ℕ) ≤ atTop) (h : IsComplexSpace R)
    {x : R.space} (p : x ∉ singular R) : s.StableAt u x := by
  obtain ⟨U,b,k⟩ := window h (isCompact_singleton (x := x))
  let V : Opens R.space := ⟨(U : Set R.space) ∩ (singular R)ᶜ,
    U.isOpen.inter (singular_closed R).isOpen_compl⟩
  have e : ∀ᶠ n in u, V ≤ (s.atIndex n).region :=
    ((s.eventually_covers _ k).filter_mono hu).mono fun _ v _ hy => v (subset_closure hy.1)
  obtain ⟨n,hv⟩ := e.exists
  obtain ⟨C,_,c,_⟩ := cut (s.good n) V hv
  refine ⟨C,by rw [c]; exact ⟨b (mem_singleton _),p⟩,e.mono fun j hj => ?_⟩
  apply Chart.included_off
  · rwa [c]
  rw [c]
  exact fun _ hy => hy.2

def Disagree (U : Opens R.space) (i j : ℕ) : Prop :=
  Failure U (s.atIndex i) (s.atIndex j) ∨ Failure U (s.atIndex j) (s.atIndex i)

theorem enlarge {U V : Opens R.space} (a : U ≤ V) {i j : ℕ}
    (e : s.Disagree U i j) : s.Disagree V i j := by
  rcases e with ⟨x,b,c,p⟩ | ⟨x,b,c,p⟩
  · exact Or.inl ⟨x,a b,c,p⟩
  exact Or.inr ⟨x,a b,c,p⟩

theorem often_disagree {x : R.space} (a : ¬ s.StableAt u x)
    (V : Opens R.space) (v : x ∈ V) (e : ∀ᶠ n in u, V ≤ (s.atIndex n).region)
    (m : ℕ) (p : V ≤ (s.atIndex m).region) : ∀ᶠ n in u, s.Disagree V m n := by
  obtain ⟨C,_,c,i⟩ := cut (s.good m) V p
  have bad : ∀ᶠ n in u, ¬ C.Included (s.atIndex n) :=
    Ultrafilter.eventually_not.mpr fun t => a ⟨C,c.symm ▸ v,t⟩
  filter_upwards [e,bad] with n hn d
  obtain ⟨D,_,g,j⟩ := cut (s.good n) V hn
  exact failure_of_distinct (s.good m) (s.good n) i j c g (fun b => d (b.trans j))

/-- Failure on every sufficiently late pair, with one subsequence for
all neighborhoods. A pair may fail in either direction. -/
def DivergesAt (x : R.space) (f : ℕ → ℕ) : Prop :=
  ∀ U : Opens R.space, x ∈ U →
    ∃ N : ℕ, ∀ m n, N ≤ m → m < n → s.Disagree U (f m) (f n)

theorem diagonal (hu : (u : Filter ℕ) ≤ atTop) (h : IsComplexSpace R)
    {x : R.space} (a : ¬ s.StableAt u x) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ s.DivergesAt x f := by
  let _ := h.countable
  obtain ⟨W,hw,k⟩ := window h (isCompact_singleton (x := x))
  obtain ⟨G,b⟩ := (𝓝 x).exists_antitone_basis
  let V : ℕ → Opens R.space := fun n => ⟨(W : Set R.space) ∩ interior (G n),
    W.isOpen.inter isOpen_interior⟩
  have v (n : ℕ) : x ∈ V n :=
    ⟨hw (mem_singleton _),mem_interior_iff_mem_nhds.mpr (b.toHasBasis.mem_of_mem (i := n) trivial)⟩
  let P := fun n => W ≤ (s.atIndex n).region
  have p : ∀ᶠ n in u, P n :=
    ((s.eventually_covers _ k).filter_mono hu).mono fun _ l => subset_closure.trans l
  have sub (i n : ℕ) (r : P n) : V i ≤ (s.atIndex n).region := fun _ hy => r hy.1
  let rel := fun m n => m < n ∧ s.Disagree (V m) m n
  have later (m : ℕ) (pm : P m) : ∀ᶠ n in u, rel m n :=
    ((eventually_gt_atTop m).filter_mono hu).and
      (s.often_disagree u a (V m) (v m) (p.mono (sub m)) m (sub m m pm))
  obtain ⟨f,_,t⟩ := exists_seq_of_forall_finset_exists P rel (by
    intro J hj
    have l : ∀ᶠ n in u, ∀ m ∈ J, rel m n := J.eventually_all.mpr fun m hm => later m (hj m hm)
    exact (p.and l).exists)
  have mono : StrictMono f := fun i j ij => (t i j ij).1
  refine ⟨f,mono,fun U hx => ?_⟩
  obtain ⟨N,_,e⟩ := b.toHasBasis.mem_iff.mp (U.isOpen.mem_nhds hx)
  refine ⟨N,fun m n hm mn => s.enlarge ?_ (t m n mn).2⟩
  exact fun y hy => e (b.antitone (hm.trans (mono.id_le m)) (interior_subset hy.2))

theorem obstruction (h : IsComplexSpace R) (hr : Reduced R)
    (bad : ¬ ∃ (G : LocRingSpC) (π : G ⟶ R), LogModification (singularIdeal R) π) :
    ∃ x ∈ singular R, ∃ f : ℕ → ℕ, StrictMono f ∧ s.DivergesAt x f := by
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have e : ¬ ∀ x, s.StableAt l x := by
    intro a
    obtain ⟨G,π,g,_⟩ := s.of_stable l h hr a
    exact bad ⟨G,π,g⟩
  obtain ⟨x,p⟩ := not_forall.mp e
  exact ⟨x,by_contra fun v => p (s.stable_regular l hl h v),s.diagonal l hl h p⟩

/-- A neighborhood chosen *after* seeing the subsequence suffices. Even
there, only a pair in every tail has to agree. -/
theorem resolve (h : IsComplexSpace R) (hr : Reduced R)
    (a : ∀ x ∈ singular R, ∀ f : ℕ → ℕ, StrictMono f →
      ∃ U : Opens R.space, x ∈ U ∧
        ∀ N : ℕ, ∃ m n, N ≤ m ∧ m < n ∧ ¬ s.Disagree U (f m) (f n)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogModification (singularIdeal R) π ∧
      Desingularization π := by
  by_contra v
  obtain ⟨x,hx,f,hf,t⟩ := s.obstruction h hr (by
    rintro ⟨G,π,b⟩
    exact v ⟨G,π,b,b.resolve⟩)
  obtain ⟨U,hU,k⟩ := a x hx f hf
  obtain ⟨N,l⟩ := t U hU
  obtain ⟨m,n,hm,mn,b⟩ := k N
  exact b (l m n hm mn)

end Sequence
end FiniteTests
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
