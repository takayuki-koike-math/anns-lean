module

public import ANNS.ChapterIII.LocalBlowMutualLifts

/-! # III.2.72. A local obstruction stated directly on the original
independent finite resolutions, without choosing maps between them. -/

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

open StrictBlowup.Descent
namespace FiniteTests
variable {A B C D : Chart (singular R)} {U : Opens R.space}

/-- Failure of lifting at a single source point over a singular point of U.
The target is the original chart with no choice of a restriction. -/
def Failure (U : Opens R.space) (C D : Chart (singular R)) : Prop :=
  ∃ x : C.top.space, C.map.val.base x ∈ U ∧ C.map.val.base x ∈ singular R ∧
    ¬ LocalLift D.map C.map x

theorem lifts_on_parts (c : A.Included C) (d : B.Included D)
    (a : A.region = U) (b : B.region = U) (p : ¬ Failure U C D) : Lifts A B := by
  have r : A.region ≤ B.region := (a.trans b.symm).le
  apply restrict_target d r
  intro x _ h
  obtain ⟨j,hj,e,_⟩ := c
  have hx : C.map.val.base (j.val.base x) ∈ U := by
    rw [map_comp _ _ e,← a]
    exact A.inside x
  rw [← e] at h
  have loc : LocalLift D.map C.map (j.val.base x) :=
    by_contra fun v => p ⟨_,hx,h,v⟩
  obtain ⟨S,i,v,hi,⟨y,hy⟩,t⟩ := loc
  obtain ⟨L,m,n,z,hm,_,k,hz,_⟩ := overlap_point j i hy.symm
  refine ⟨L,m,n ≫ v,hm,⟨z,hz⟩,?_⟩
  rw [Category.assoc,t,← Category.assoc,← k,Category.assoc,e]

/-- An obstruction on restrictions forces failure of one of the two local
lifts on the original spaces. No reference to the intermediate centers. -/
theorem failure_of_distinct (c : Good C) (d : Good D) (i : A.Included C)
    (j : B.Included D) (a : A.region = U) (b : B.region = U) (v : ¬ A.Included B) :
    Failure U C D ∨ Failure U D C := by
  by_contra! h
  obtain ⟨P,g,e,k⟩ := cut c U (a ▸ i.region)
  obtain ⟨Q,t,f,l⟩ := cut d U (b ▸ j.region)
  have m := same_region g t (e.trans f.symm)
    (lifts_on_parts k l e f h.1) (lifts_on_parts l k f e h.2)
  exact v (((i.of_region k (a.trans e.symm).le).trans m).trans
    (l.of_region j (f.trans b.symm).le))

def Separated (s : Samples R) (U : Opens R.space) (K : Set R.space) : Prop :=
  ∃ f : ℕ → s.index, (∀ n, K ∪ (U : Set R.space) ⊆ (s.chart (f n)).region) ∧
    ∀ m n, m < n → Failure U (s.chart (f m)) (s.chart (f n)) ∨
      Failure U (s.chart (f n)) (s.chart (f m))

theorem Escapes.separated {s : Samples R} {K : Set R.space} (a : Escapes s U K) :
    Separated s U K := by
  obtain ⟨F,h,b⟩ := a
  choose f p q using fun n => (h n).2
  refine ⟨f,fun n => union_subset (p n) ?_,fun m n w =>
    failure_of_distinct (s.good _) (s.good _) (q m) (q n) (h m).1 (h n).1 (b m n w)⟩
  rw [← (h n).1]
  exact (q n).region

/-- The singular point is fixed before choosing the neighborhood and the
compact threshold. The points where lifts fail may depend on the pair. -/
theorem persistent_failure (s : Samples R) (h : IsComplexSpace R) (hr : Reduced R)
    (b : ¬ ∃ (G : LocRingSpC) (π : G ⟶ R), LogModification (singularIdeal R) π) :
    ∃ x ∈ singular R, ∀ U : Opens R.space, x ∈ U →
      IsCompact (closure (U : Set R.space)) → ∀ K : Set R.space, IsCompact K → Separated s U K := by
  obtain ⟨x,hx,e⟩ := obstruction s h hr b
  exact ⟨x,hx,fun U u k K l => (e U u k K l).separated⟩

/-- It suffices to find one pair admitting both local lifts in each infinite
sequence, on a fixed window for each singular point. -/
theorem of_local_lifts (s : Samples R) (h : IsComplexSpace R) (hr : Reduced R)
    (a : ∀ x ∈ singular R, ∃ (U : Opens R.space) (K : Set R.space),
      x ∈ U ∧ IsCompact (closure (U : Set R.space)) ∧ IsCompact K ∧
      ∀ f : ℕ → s.index, (∀ n, K ∪ (U : Set R.space) ⊆ (s.chart (f n)).region) →
        ∃ m n, m < n ∧ ¬ Failure U (s.chart (f m)) (s.chart (f n)) ∧
          ¬ Failure U (s.chart (f n)) (s.chart (f m))) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogModification (singularIdeal R) π ∧
      Desingularization π := by
  apply of_no_escape s h hr
  intro x hx
  obtain ⟨U,K,u,v,k,t⟩ := a x hx
  refine ⟨U,K,u,v,k,fun e => ?_⟩
  obtain ⟨f,p,q⟩ := e.separated
  obtain ⟨m,n,w,l,r⟩ := t f p
  exact (q m n w).elim l r

end FiniteTests
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
