module

public import ANNS.ChapterIII.LocalBlowCenterFactor

/-! # III.2.72. An obstruction to extraction using only individual
factorizations, dimensions and ideal divisibility on their centers -/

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
variable {R T N B P : LocRingSpC} {n : ℕ} {A : Set B.space} {W : Set R.space}
  {π : T ⟶ R} {i : R ⟶ B} {f : N ⟶ B} {x : N.space}

open Dimension
variable {C D : Chart (singular R)} {U : Opens R.space}

/-- An intermediate center over b whose ideal does not divide any power
of the pulled back singular ideal. No map from another resolution occurs. -/
def CenterOver (D : Chart (singular R)) (b : R.space) : Prop :=
  ∃ (P Q : LocRingSpC) (σ : P ⟶ D.base) (β : Q ⟶ P) (τ : D.top ⟶ Q)
    (Z : Set P.space) (k r : ℕ),
    Steps σ (D.incl.val.base ⁻¹' singular R) k ∧ Stage β Z ∧
      Z ⊆ (σ ≫ D.incl).val.base ⁻¹' singular R ∧
      Steps τ ((β ≫ σ ≫ D.incl).val.base ⁻¹' singular R) r ∧
      τ ≫ β ≫ σ = D.proj ∧ ExceptionalCenter (σ ≫ D.incl) Z b

/-- Both tests concern one and the same point of the base. -/
def CenterPair (U : Opens R.space) (C D : Chart (singular R)) : Prop :=
  ∃ y : C.top.space, C.map.val.base y ∈ U ∧ C.map.val.base y ∈ singular R ∧
    1 < localDim C.top y ∧ CenterOver D (C.map.val.base y)

theorem Failure.center_pair (a : Good C) (b : Good D) (u : U ≤ D.region)
    (t : Failure U C D) : CenterPair U C D := by
  obtain ⟨y,hy,hx,p⟩ := t
  obtain ⟨n,s⟩ := b.steps
  rw [singular_support b.proper.target,← SingularLocus.preimage_open D.incl] at s
  obtain ⟨P,Q,σ,β,τ,Z,k,r,_,g,w,j,e,l,m⟩ := (no_lift_iff_center a (u hy) s).mp p
  exact ⟨y,hy,hx,m.high a.smooth,P,Q,σ,β,τ,Z,k,r,g,w,j,e,l,m.exceptional a w.over.analytic⟩

namespace Sequence

variable (s : Sequence R)

/-- A necessary obstruction for a subsequence that separates on all
neighborhoods. Neither test mentions a lift or compares two center orders. -/
def CenterPairsAt (x : R.space) (f : ℕ → ℕ) : Prop :=
  ∀ U : Opens R.space, x ∈ U → ∃ N : ℕ, ∀ m n, N ≤ m → m < n →
    CenterPair U (s.atIndex (f m)) (s.atIndex (f n)) ∨
      CenterPair U (s.atIndex (f n)) (s.atIndex (f m))

theorem center_alternative (h : IsComplexSpace R) :
    Nonempty (LimitData s) ∨
      ∃ x ∈ singular R, ∃ f : ℕ → ℕ, StrictMono f ∧ s.CenterPairsAt x f := by
  rcases s.alternative h with ok | ⟨x,hx,f,hf,d⟩
  · exact Or.inl ok
  refine Or.inr ⟨x,hx,f,hf,fun U hu => ?_⟩
  obtain ⟨W,hw,k⟩ := window h (isCompact_singleton (x := x))
  obtain ⟨N,p⟩ := d (U ⊓ W) ⟨hu,hw (mem_singleton _)⟩
  obtain ⟨M,e⟩ := eventually_atTop.1 (s.eventually_covers _ k)
  have sub (j : ℕ) (t : M ≤ j) : U ⊓ W ≤ (s.atIndex (f j)).region :=
    fun _ y => e _ (t.trans (hf.id_le j)) (subset_closure y.2)
  have grow {C D : Chart (singular R)} (t : CenterPair (U ⊓ W) C D) : CenterPair U C D := by
    obtain ⟨y,hy,a⟩ := t
    exact ⟨y,hy.1,a⟩
  refine ⟨max M N,fun m n r l => ?_⟩
  have u := (le_max_left _ _).trans r
  rcases p m n ((le_max_right _ _).trans r) l with v | v
  · exact Or.inl (grow (v.center_pair (s.good _) (s.good _) (sub n (u.trans l.le))))
  exact Or.inr (grow (v.center_pair (s.good _) (s.good _) (sub m u)))

theorem extract_of_centers (h : IsComplexSpace R)
    (a : ∀ x ∈ singular R, ∀ f : ℕ → ℕ, StrictMono f →
      ∃ U : Opens R.space, x ∈ U ∧ ∀ N : ℕ, ∃ m n, N ≤ m ∧ m < n ∧
        ¬ CenterPair U (s.atIndex (f m)) (s.atIndex (f n)) ∧
        ¬ CenterPair U (s.atIndex (f n)) (s.atIndex (f m))) :
    Nonempty s.LimitData := by
  apply (s.center_alternative h).resolve_right
  rintro ⟨x,hx,f,hf,d⟩
  obtain ⟨U,hu,t⟩ := a x hx f hf
  obtain ⟨N,p⟩ := d U hu
  obtain ⟨m,n,r,l,u,v⟩ := t N
  exact (p m n r l).elim u v

end Sequence
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteTests
