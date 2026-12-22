module

public import ANNS.ChapterIII.SyncCompare

/-! # ANNS III.2.71–72. A finite controlled resolution of each ordered monomial input -/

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

theorem Peel.unrestricted (x : Peel m F e w r) (h : IsComplexManifold R) :
    r.Unrestricted := by
  induction x with
  | @done R ι F e w d =>
    have g := example_2_31_i h
    exact iso_over g g (Components.manifold_reduced h) (Components.manifold_reduced h) (Iso.refl R)
  | step _ s _ ih => exact ⟨trivial,ih (RegularCenter.manifold h s)⟩

/-- For any finite list of boundary exponents there is a complete
controlled resolution with no shrinking. Any two outputs certified
by this construction agree on all common marked charts. -/
theorem ordered_monomial [Fintype ι] (hm : 0 < m) (h : Boundary F)
    (g : Γ.Generated) (v : Γ.Labels F) (e : ι → ℕ) (d : Listing w) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k),
      Peel m F e w r ∧ r.Unrestricted ∧ r.Ends (single h e) m ∅ ∧
      History Γ h.manifold (covered (w.map F)) univ r := by
  obtain ⟨T,π,k,r,x⟩ := canPeel hm h e w
  rw [d.covered_eq F]
  exact ⟨T,π,k,r,x,x.unrestricted h.manifold,x.ends hm h,x.history hm h g v⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
