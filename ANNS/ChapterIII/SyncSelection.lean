module

public import ANNS.ChapterIII.SyncBand

/-! # ANNS III.2.71–72. A coherent ideal agreeing with the marker exactly where needed -/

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

theorem local_of_stalks {P₀ : Marked.System R}
    (b : ∀ x, ∃ M : FiniteIdeal R, ∀ᶠ y in 𝓝 x, P₀ y = M.atPoint y) :
    Local P₀ := by
  intro x
  obtain ⟨M,e⟩ := b x
  obtain ⟨V,hv,tv,q⟩ := mem_nhds_iff.mp e
  obtain ⟨U,hu,d,z,t⟩ := M.locality x
  let W : Opens R.space := ⟨V,tv⟩
  have l : U ⊓ W ≤ U := inf_le_left
  refine ⟨U ⊓ W,⟨hu,q⟩,d,fun j => LocalEquation.cut l (z j),?_⟩
  intro y hy
  exact (hv hy.2).trans (t.cut l y hy)

namespace Band

variable (b : Band A m H₀ k₀)

theorem local_selected : Local b.selected := by
  apply local_of_stalks
  intro x
  by_cases e : ranks A x = H₀
  · exact ⟨_,b.near_equal e⟩
  · exact ⟨_,b.near_unit e⟩

def trimmed : FiniteIdeal R := FiniteIdeal.realize b.local_selected

theorem trimmed_at (x : R.space) :
    b.trimmed.atPoint x = if ranks A x = H₀ then b.raw.atPoint x else ⊤ :=
  FiniteIdeal.realize_at _ x

theorem active (e : x ∈ b.trimmed.ideal.support) : ranks A x = H₀ := by
  by_contra h
  exact b.trimmed.ideal.mem_support.mp e ((b.trimmed_at x).trans (ite_eq_right h))

end Band

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
