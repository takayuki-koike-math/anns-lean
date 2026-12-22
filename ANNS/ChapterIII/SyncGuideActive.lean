module

public import ANNS.ChapterIII.SyncGuideAway

/-! # ANNS III.2.71–72. Exact comparison with the original jet tests over the fixed profile -/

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

namespace Band

theorem raw_follow (g : r.Follow b.guide (markOf m H₀ k₀) N₁) :
    ∃ D : FiniteIdeal T, r.Follow b.raw (weightOf m H₀ k₀) D ∧
      ∀ y : T.space, ranks A (π.val.base y) = H₀ →
        (y ∈ locus N₁.ideal (markOf m H₀ k₀) ↔ y ∈ locus D.ideal (weightOf m H₀ k₀)) := by
  unfold guide markOf at g
  obtain ⟨D,E,u,v,rfl⟩ := g.split_mix b.space.manifold b.positive b.positive
  refine ⟨D,u,?_⟩
  intro y d
  obtain ⟨ε,w,_⟩ := route_lift r b.space.manifold y
  rw [markOf,FiniteIdeal.locus_mix (r.manifold b.space.manifold) b.positive b.positive,
    mem_inter_iff,controlled_locus b.space.manifold u w,controlled_locus b.space.manifold v w,
    b.trimmed_at,ite_eq_left d,and_self]

theorem central (g : r.Follow b.guide (markOf m H₀ k₀) N₁)
    (d : PresentationOfSize C m)
    (s₀ : StrictData (A.pull π) C (r.exceptionalProduct b.space.manifold))
    (u : H₀ 1 = 0) : locus N₁.ideal (markOf m H₀ k₀) ⊆ locus C.ideal 2 := by
  intro y hy
  have l : ranks A (π.val.base y) = H₀ :=
    Classical.byContradiction fun z => (away g d s₀ z).1 hy
  obtain ⟨D,p,t⟩ := raw_follow g
  let _ := ((corollary_2_5 b.space.manifold).2 (π.val.base y)).1
  let _ := ((corollary_2_5 d.manifold).2 y).1
  obtain ⟨W⟩ := axes_at (b.space.pure (π.val.base y))
  obtain ⟨W₁⟩ := axes_at (d.pure y)
  obtain ⟨ε,e,z⟩ := passage_at b.space.manifold s₀ y
  have v := (Marker.at_iff b.space b.marker p e u b.window).mp ((t y l).mp hy)
  exact persistsHigh.apply W W₁ z b.window u l (Checks.threshold W le_rfl v)

end Band

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
