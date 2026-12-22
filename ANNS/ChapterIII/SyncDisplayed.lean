module

public import ANNS.ChapterIII.SyncWindow

/-! # ANNS III.2.71–72. Resolution with the layers of a given invertible ideal -/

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
variable {i₀ : ι} {j₀ : σ} {d₁ d₂ : ℕ}

def displayed : Method where
  accepts {R _ _ _} α A m r :=
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Set R.space) (w : List ι) (d : ℕ),
      w.map F = α ∧ Listing w ∧ SplitAt F A d ∧
      Peel m (layers F A d) bandWeight (block w (d+1)) r

theorem displayed_agrees : displayed.Agrees displayed := by
  constructor
  intro R S T L π ρ k l m α β A B r s a x y hm p f v
  obtain ⟨ι,_,F,w,d₁,rfl,d,h,u⟩ := x.rule
  obtain ⟨σ,_,B₀,z,d₂,rfl,c,g,t⟩ := y.rule
  exact u.together t hm h.axes g.axes (d.block_of _) (c.block_of _) p.forward
    (v.split d c h g f)

theorem SplitAt.solves [Fintype ι] (p : SplitAt F A d) (hm : 0 < m)
    (v : Listing w) (g : Γ.Generated) (l : Γ.Labels F) (x : Γ.Keeps A) :
    displayed.Solves Γ p.original.manifold (w.map F) A m K := by
  obtain ⟨T,π,k,r,u⟩ := canPeel hm p.axes bandWeight (block w (d+1))
  refine ⟨T,π,k,r,⟨p.original.manifold,?_,⟨ι,_,F,w,d,rfl,v,p,u⟩⟩,?_⟩
  · rw [p.value]
    exact u.ends hm p.axes
  · rw [v.covered_eq F,← p.support]
    exact u.history hm p.axes g (l.layers x d)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
