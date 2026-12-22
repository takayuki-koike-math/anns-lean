module

public import ANNS.ChapterIII.LocalSyncLow
public import ANNS.ChapterIII.LocalSyncSquares

/-! # III.2.72. Local synchronization suffices on the high-dimensional singular locus -/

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

open Dimension
variable {C D : LocalBlowups.Chart (singular R)} {U : Opens R.space}

/-- The existence of actual retained routes is free for any finite
factorization. Comparing the choices is a separate issue. -/
theorem route_of_steps {W : Set R.space} (p : Steps π W k) :
    ∃ r : Route π k, Within r W ∧ Retains r univ ∧ r.Unrestricted := by
  induction p with
  | iso h =>
    obtain ⟨e,rfl⟩ := iso_of_empty h
    let _ := iso_open e
    exact ⟨.chart e.hom,trivial,fun y _ => h.onto y,h⟩
  | single b z => exact ⟨.blow b,z,trivial,trivial⟩
  | comp _ _ u v =>
    obtain ⟨r,a,b,c⟩ := u
    obtain ⟨s,d,e,f⟩ := v
    exact ⟨r.comp s,⟨a,d⟩,b.comp (e.mono (subset_univ _)),c,f⟩

def MatchedAt (C D : LocalBlowups.Chart (singular R)) (x : R.space) : Prop :=
  ∃ (G : LocRingSpC) (i : G ⟶ C.base) (j : G ⟶ D.base),
    LocallyRingedSpace.IsOpenImmersion i.val ∧ LocallyRingedSpace.IsOpenImmersion j.val ∧
    i ≫ C.incl = j ≫ D.incl ∧ x ∈ range (i ≫ C.incl).val.base ∧
    ∃ (k l : ℕ) (r : Route C.proj k) (s : Route D.proj l) (a : Pairs C.base D.base),
      a.relates i j ∧ Retains r (range i.val.base) ∧ Retains s (range j.val.base) ∧
      Together a r s

theorem MatchedAt.flip {x : R.space} (p : MatchedAt C D x) : MatchedAt D C x := by
  obtain ⟨G,i,j,hi,hj,e,u,k,l,r,s,a,v,w,t,z⟩ := p
  exact ⟨G,j,i,hj,hi,e.symm,by rwa [← e],l,k,s,r,a.flip,v,t,w,z.flip⟩

theorem MatchedAt.lift {x : C.top.space} (p : MatchedAt C D (C.map.val.base x)) :
    LocalLift D.map C.map x := by
  obtain ⟨G,i,j,hi,hj,e,⟨b,hb⟩,k,l,r,s,a,v,w,t,z⟩ := p
  obtain ⟨P,q,⟨M⟩,⟨N⟩⟩ := synchronized_squares z v w t
  exact local_of_squares e M N ⟨b,(embedding C.incl).injective hb⟩

theorem no_failure_high (h : IsComplexSpace R) (a : Good C) (b : Good D)
    (p : U ≤ D.region)
    (t : ∀ x ∈ U, x ∈ singular R → 1 < localDim R x → MatchedAt C D x) :
    ¬ Failure U C D := by
  rintro ⟨y,w,s,v⟩
  by_cases k : 1 < localDim R (C.map.val.base y)
  · exact v (t _ w s k).lift
  obtain ⟨n,u⟩ := b.steps
  rw [singular_support b.proper.target,← SingularLocus.preimage_open D.incl] at u
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,l⟩ := (no_lift_iff_center a (p w) u).mp v
  exact k (lt_of_lt_of_le (l.high a.smooth) (dimension_bound h a y))

/-- The two histories may depend on the point in the chosen open.
Only one pair of indices in each tail has to work on the whole open. -/
theorem Sequence.extract_synchronized (z : FiniteTests.Sequence R) (h : IsComplexSpace R)
    (a : ∀ x ∈ singular R, 1 < localDim R x → ∀ f : ℕ → ℕ, StrictMono f →
      ∃ U : Opens R.space, x ∈ U ∧ ∀ N : ℕ, ∃ m n, N ≤ m ∧ m < n ∧
        U ≤ (z.atIndex (f m)).region ∧ U ≤ (z.atIndex (f n)).region ∧
        ∀ y ∈ U, y ∈ singular R → 1 < localDim R y →
          MatchedAt (z.atIndex (f m)) (z.atIndex (f n)) y) :
    Nonempty z.LimitData := by
  apply z.extract_high h
  intro x hx l f hf
  obtain ⟨U,u,e⟩ := a x hx l f hf
  refine ⟨U,u,fun N => ?_⟩
  obtain ⟨m,n,m₀,mn,v,w,t⟩ := e N
  exact ⟨m,n,m₀,mn,not_or.mpr ⟨no_failure_high h (z.good _) (z.good _) w t,
    no_failure_high h (z.good _) (z.good _) v (fun y q s k => (t y q s k).flip)⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
