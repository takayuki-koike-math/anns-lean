module

public import ANNS.ChapterIII.LocalCrossingFinal

/-! # ANNS III.2.71–72. Resolving all normal crossings of bounded branch count without a common embedding -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

open Separation
variable {P Q : SetGerm R x} {c : T ⟶ R} {b : S ⟶ R}

open Depth
variable {k d : ℕ} {E : σ → Set R.space}

attribute [local instance] Piece.immersion Piece.fin
variable (a : Piece E)

/-- If at most n+1 branches meet, n blow-ups suffice. Empty deepest
loci are skipped, so every actual center is nonempty and singular. -/
theorem induction_bound (n : ℕ) :
    ∀ {σ : Type} [Fintype σ] {R : LocRingSpC} {E : σ → Set R.space},
      IsComplexSpace R → Reduced R → Charts E → Bounded R (n+1) →
      ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ),
        Run π m ∧ m ≤ n ∧ Labelled T (π.val.base ⁻¹' tracked E) := by
  induction n with
  | zero =>
    intro σ t R E h _ g b
    obtain ⟨k,hl⟩ := g.last h b
    exact ⟨_,𝟙 _,0,.stop k,le_rfl,hl⟩
  | succ n ih =>
    intro σ t R E h hr g b
    rcases Set.eq_empty_or_nonempty (atLeast R (n+1+1)) with he|he
    · have h' : Bounded R (n+1) := by
        intro x
        exact le_of_not_gt fun hx => (eq_empty_iff_forall_notMem.mp he x) hx
      obtain ⟨T,π,m,r,hm,v⟩ := ih h hr g h'
      exact ⟨T,π,m,r,hm.trans (Nat.le_succ _),v⟩
    have hn : 2 ≤ n+1+1 := by omega
    obtain ⟨T,π,d,u,_⟩ := g.stage h hr b hn
    obtain ⟨k,hk⟩ := g.up b hn d
    have hs := g.subset h hn
    obtain ⟨S,f,m,r,hm,hb⟩ := ih u.source u.sourceReduced k hk
    rw [← tracked_eq u hs E] at hb
    exact ⟨S,f ≫ π,m+1,.step d he hs (singular_above u hs) r,Nat.succ_le_succ hm,hb⟩

theorem NC.resolve (g : NC R) (h : IsComplexSpace R) (hr : Reduced R)
    (b : Bounded R (n+1)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ),
      Run π m ∧ m ≤ n ∧ Labelled T (π.val.base ⁻¹' singular R) := by
  obtain ⟨T,π,m,r,hm,v⟩ := induction_bound n h hr g b
  rw [start] at v
  exact ⟨T,π,m,r,hm,v⟩

theorem NC.bound (g : NC R) (h : IsComplexSpace R) (hr : Reduced R)
    (b : Bounded R (n+1)) : Desingularizes R n := by
  obtain ⟨T,π,m,r,hm,v⟩ := g.resolve h hr b
  exact Separation.of_steps h hr r.smooth r.steps hm v.simple

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
