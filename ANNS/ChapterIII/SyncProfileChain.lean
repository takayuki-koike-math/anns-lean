module

public import ANNS.ChapterIII.SyncProperStep

/-! # ANNS III.2.71–72. Canonical cutoff and finite chains of strict profile improvements -/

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
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R S T L G N Q P : LocRingSpC} {n m k d l : ℕ} {ι σ : Type}
variable {π : T ⟶ R} {ρ : L ⟶ S} {τ : N ⟶ T} {θ : Q ⟶ L}
variable {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ T} {g : G ⟶ L} {q : P ⟶ G}
variable {Z K U : Set R.space} {W E V : Set S.space} {X : Set T.space} {Y : Set L.space}
variable {A M : FiniteIdeal R} {B H₁ : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L}
variable {r : Route π k} {s : Route ρ l} {t : Route τ d} {u : Route θ m}
variable {F : ι → Set R.space} {H : ι → Set S.space}
variable {a : Pairs R S}
open Samuel MinimalAmbient ANNS.ChapterIII.ComplexTangent
open LocalCoordinates SurfaceDescent SurfaceDescent.Curve
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
    {H₀ : ℕ → ℕ} {c₀ k₀ : ℕ} {x : R.space} {y : T.space}
    {M₁ : FiniteIdeal S} {N₁ : FiniteIdeal T}
variable {b : Band A m H₀ k₀} {c : Band B m H₀ k₀}
    {ε : LocalRing T y} {E₁ F₁ : FiniteIdeal T}
variable {J₀ : FiniteIdeal R} {C₀ : FiniteIdeal T} {D₀ : FiniteIdeal L}
    {A₂ : FiniteIdeal N} {B₂ : FiniteIdeal Q}
variable {H₂ : ℕ → ℕ} {d₁ d₂ : ℕ}

/-- Fixed before choosing any open sets, embeddings or compact targets. -/
def depth (m : ℕ) (H₀ : ℕ → ℕ) := Classical.choose (window (Fin m) H₀)

theorem depth_window (m : ℕ) (H₀ : ℕ → ℕ) : Window (Fin m) H₀ (depth m H₀) :=
  Classical.choose_spec (window (Fin m) H₀)

structure Improvement (m : ℕ) (H₀ : ℕ → ℕ) (A : FiniteIdeal R)
    (r : Route π k) (C : FiniteIdeal T) : Prop where
  band : Band A m H₀ (depth m H₀)
  high : H₀ 1 = 0
  run : band.Run r
  proper : ProperPath r A C

theorem Improvement.after (v : Improvement m H₀ A r C) : ∀ y, Better (ranks C y) H₀ :=
  Band.uniform v.run (v.proper.space v.band.space) (v.proper.data v.band.space) v.high

/-- The additional natural number counts chart restrictions and whole improvements.
It does not bound the number of blowups within an improvement. -/
inductive ProfileChain (m : ℕ) : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} →
    ℕ → FiniteIdeal R → Route π k → FiniteIdeal T → Prop
  | stop {R : LocRingSpC} {A : FiniteIdeal R} (u : locus A.ideal 2 = ∅) :
      ProfileChain m 0 A (idle R) A
  | narrow {R T N : LocRingSpC} (i : T ⟶ R) [hi : LocallyRingedSpace.IsOpenImmersion i.val]
      {τ : N ⟶ T} {d j : ℕ} {t : Route τ d} {A : FiniteIdeal R} {D : FiniteIdeal N}
      (v : ProfileChain m j (A.pull i) t D) :
      ProfileChain m (j+1) A ((Route.chart i).comp t) D
  | improve {R T N : LocRingSpC} {π : T ⟶ R} {τ : N ⟶ T} {k d j : ℕ}
      {r : Route π k} {t : Route τ d} {A : FiniteIdeal R} {C : FiniteIdeal T} {D : FiniteIdeal N}
      {H₀ : ℕ → ℕ} (p : Improvement m H₀ A r C) (v : ProfileChain m j C t D) :
      ProfileChain m (j+1) A (r.comp t) D

namespace ProfileChain

theorem proper (v : ProfileChain m d₁ A r C) : ProperPath r A C := by
  induction v with
  | stop => exact (FiniteIdeal.pull_id _).symm
  | narrow i _ ih => exact (ProperPath.chart i).comp ih
  | improve p _ ih => exact p.proper.comp ih

theorem clear (v : ProfileChain m d₁ A r C) : locus C.ideal 2 = ∅ := by
  induction v with
  | stop u => exact u
  | narrow _ _ ih | improve _ _ ih => exact ih

end ProfileChain

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
