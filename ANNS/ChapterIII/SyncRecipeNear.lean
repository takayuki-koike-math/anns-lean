module

public import ANNS.ChapterIII.SyncRecipeStalk

/-! # ANNS III.2.71–72. Relative openness of the prescribed profile inside the support of the marker -/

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

theorem support_near_of_radical (M A : FiniteIdeal R)
    (e : M.atPoint x ≤ (radical A.ideal).atPoint x) :
    ∀ᶠ y in 𝓝 x, y ∈ A.ideal.support → y ∈ M.ideal.support := by
  filter_upwards [StalkComparison.le_near M.ideal (radical A.ideal)
    (M.ideal.finite_iff.mp M.finite x) e] with y hy
  rw [radical_stalk] at hy
  rw [DefiningIdeal.mem_support,DefiningIdeal.mem_support]
  intro h t
  have q : (1 : LocalRing R y) ∈ (A.ideal.atPoint y).radical := hy (by rw [t]; trivial)
  obtain ⟨n,b⟩ := q
  exact (Ideal.ne_top_iff_one _).mp h (by simpa using b)

theorem rank_near_marker (p : PresentationOfSize A m) (w : Window (Fin m) H₀ k₀)
    (e : ranks A x = H₀) (i : ℕ) :
    ∀ᶠ y in 𝓝 x, y ∈ (jetMark p.manifold A m H₀ k₀).ideal.support →
      ranks A y i ≤ H₀ i := by
  have t := support_near_of_radical _ _ (jetMark_all p w e i)
  rw [← rank_subset] at t
  exact t

theorem all_near_marker (p : PresentationOfSize A m) (w : Window (Fin m) H₀ k₀)
    (e : ranks A x = H₀) :
    ∀ᶠ y in 𝓝 x, y ∈ (jetMark p.manifold A m H₀ k₀).ideal.support →
      ranks A y = H₀ := by
  obtain ⟨b,l⟩ := compact_bounds p.manifold A H₀ (isCompact_singleton (x := x))
  have j := mem_interior_iff_mem_nhds.mp (l (mem_singleton x))
  have u : ∀ᶠ y in 𝓝 x, ∀ i : Fin (b+1),
      y ∈ (jetMark p.manifold A m H₀ k₀).ideal.support → ranks A y i.val ≤ H₀ i.val :=
    Filter.eventually_all.mpr fun i => rank_near_marker p w e i.val
  have a : x ∈ {x | AtLeast (ranks A x) H₀} := by
    change AtLeast (ranks A x) H₀
    rw [e]; exact le_rfl
  filter_upwards [j,u,(lower_open p H₀).eventually_mem a] with y hy v t
  intro h
  exact AtLeast.equal t (hy fun i hi => v ⟨i,Nat.lt_succ_of_le hi⟩ h)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
