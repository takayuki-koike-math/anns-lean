module

public import ANNS.ChapterIII.SyncRecipeNear

/-! # ANNS III.2.71–72. Restricting the support of a marker to the exact profile -/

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

/-- The hypotheses at the start of a single improvement of the profile. -/
structure Band (A : FiniteIdeal R) (m : ℕ) (H₀ : ℕ → ℕ) (k₀ : ℕ) : Prop where
  space : PresentationOfSize A m
  bound : ∀ x, Samuel.AtLeast (ranks A x) H₀
  window : Window (Fin m) H₀ k₀

namespace Band

variable (b : Band A m H₀ k₀)

def raw := jetMark b.space.manifold A m H₀ k₀

def selected : Marked.System R :=
  fun x => if ranks A x = H₀ then b.raw.atPoint x else ⊤

theorem near_equal (e : ranks A x = H₀) :
    ∀ᶠ y in 𝓝 x, b.selected y = b.raw.atPoint y := by
  filter_upwards [all_near_marker b.space b.window e] with y hy
  rw [selected]
  split
  · rfl
  next v =>
    exact (not_ne_iff.mp (fun u => v (hy (b.raw.ideal.mem_support.mpr u)))).symm

theorem near_unit (e : ranks A x ≠ H₀) :
    ∀ᶠ y in 𝓝 x, b.selected y = (1 : FiniteIdeal R).atPoint y := by
  have u := (lower_ranks A b.space.manifold).improved H₀
  filter_upwards [u.eventually_mem (show x ∈ {z | Better (ranks A z) H₀}
    from Samuel.AtLeast.improve (b.bound _) e)] with y hy
  have q : ranks A y ≠ H₀ := fun l =>
    ne_of_lt (show toLex H₀ < toLex (ranks A y) from hy) (congrArg toLex l.symm)
  rw [selected,ite_eq_right q,FiniteIdeal.one_at,Ideal.one_eq_top]

end Band

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
