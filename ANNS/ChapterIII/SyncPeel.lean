module

public import ANNS.ChapterIII.SyncOmit

/-! # ANNS III.2.71–72. Actual sequences selected by the ordered incidence rule -/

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
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {γ : List (Set T.space)} {δ : List (Set L.space)}
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {y : IsComplexManifold S}
open Threshold
variable {w : List ι} {z : List σ} {I J : Finset ι} {I₁ J₁ : Finset σ}
    {e : ι → ℕ} {b : σ → ℕ} {μ : Faces ι} {ν : Faces σ}
    {p N₀ : ℕ} {B₀ : σ → Set S.space}

/-- A null route as an actual morphism, useful at the end of a resolution. -/
def idle (R : LocRingSpC) : Route (𝟙 R) 0 :=
  @Route.chart R R (𝟙 R) (iso_open (Iso.refl R))

theorem History.idle_route (Γ : Comparisons R) (h : IsComplexManifold R) (Z K : Set R.space) :
    History Γ h Z K (idle R) := by
  exact ⟨fun x _ => ⟨x,rfl⟩,trivial,trivial⟩

/-- The incidence pattern is computed anew on each space. In particular
the scheduling rule does not depend on a compact target or a dimension bound. -/
inductive Peel (m : ℕ) : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} → {ι : Type} →
    (ι → Set R.space) → (ι → ℕ) → List ι → Route π k → Prop
  | done {R : LocRingSpC} {ι : Type} {F : ι → Set R.space} {e : ι → ℕ} {w : List ι}
      (d : Below (faces F) e m) : Peel m F e w (idle R)
  | step {R T N : LocRingSpC} {π : T ⟶ R} {τ : N ⟶ T} {k : ℕ}
      {ι : Type} {F : ι → Set R.space} {e : ι → ℕ} {w : List ι} {I : Finset ι}
      {t : Route τ k} (c : Best (faces F) e m w I) (s : Stage π (Monomial.stratum F I))
      (p : Peel m (after π F (Monomial.stratum F I)) (divideAt I e m) (none :: w.map some) t) :
      Peel m F e w ((Route.blow s).comp t)

def CanPeel (m : ℕ) (F : ι → Set R.space) (e : ι → ℕ) (w : List ι) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k), Peel m F e w r

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
