module

public import ANNS.ChapterIII.SyncMinimalCharts

/-! # ANNS III.2.71–72. Minimal embeddings from one germ into arbitrary manifolds of the same dimension -/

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
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {A M C : FiniteIdeal R} {B H₁ D : FiniteIdeal S}
    {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal L} {P₀ M₀ : FiniteIdeal P} {Q₀ N₀ : FiniteIdeal Q}
    {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ P} {g : G ⟶ Q}
    {i₁ : G ⟶ T} {j₁ : G ⟶ L} {f₁ : G ⟶ U} {g₁ : G ⟶ V}
    {i₂ : J ⟶ R} {j₂ : J ⟶ S} {f₂ : J ⟶ P} {g₂ : J ⟶ Q}
    {q : G ⟶ J} {j₃ : R ⟶ P} {j₄ : R ⟶ Q} {r₃ : T ⟶ U} {r₄ : T ⟶ V}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S} {x₀ : R.space}
variable {Γ : Comparisons R} {Δ : Comparisons S}
open LocalBlowups MinimalAmbient CompactPart
attribute [local instance] SharedOpen.lOpen SharedOpen.rOpen
variable {w : SharedOpen R S} {z : SharedOpen P Q}
    {r₁ : Route τ d} {s₁ : Route θ e} {t₁ : Route ξ k} {u₁ : Route η l}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing Atlas ChartModel
open SurfaceDescent.Curve SurfaceDescent Dimension Components
open Branches Monomial.Parameters
variable {x : G.space} {Ω : Opens (H (n+1))} {U₀ : Opens R.space} {V₀ : Opens S.space}

theorem paired_near (a : i.val.base x ∈ U₀) (b : j.val.base x ∈ V₀)
    (s : Sections R.space U₀) (t : Sections S.space V₀)
    (e : Pullback.sharp i x (germAt R a s) = Pullback.sharp j x (germAt S b t)) :
    ∀ᶠ z in 𝓝 x, ∀ (v : i.val.base z ∈ U₀) (w : j.val.base z ∈ V₀),
      Pullback.sharp i z (germAt R v s) = Pullback.sharp j z (germAt S w t) := by
  have h : germAt G (U := pre i U₀) a (read i le_rfl s) =
      germAt G (U := pre j V₀) b (read j le_rfl t) := by
    rw [germ_read,germ_read]
    exact e
  filter_upwards [germ_spreads _ _ _ _ h] with z hz
  intro v w
  have y := hz v w
  rw [germ_read,germ_read] at y
  exact y

theorem paired_minimal (p : MinimalAt i x) (q : MinimalAt j x)
    (a : ModeledAt R (i.val.base x) (n+1)) (b : ModeledAt S (j.val.base x) (n+1))
    (h : IsComplexManifold R) (g : IsComplexManifold S) :
    ∃ w : SharedOpen R S, ∀ᶠ z in 𝓝 x, w.Matches (i.val.base z) (j.val.base z) := by
  obtain ⟨D,o,F,U,hf,hu,l,r,t⟩ := paired_coordinates p q a b h g
  have e := fun k => paired_near (i := i) (j := j) (x := x) (U₀ := imageOpen F ⊤)
    (V₀ := imageOpen U ⊤) ⟨o,trivial,l⟩ ⟨o,trivial,r⟩ (chartSection F k) (chartSection U k) (t k)
  refine ⟨⟨_,F,U,hf,hu⟩,?_⟩
  filter_upwards [(pre i (imageOpen F ⊤)).isOpen.mem_nhds
    (show x ∈ pre i (imageOpen F ⊤) from ⟨o,trivial,l⟩),
    (pre j (imageOpen U ⊤)).isOpen.mem_nhds
    (show x ∈ pre j (imageOpen U ⊤) from ⟨o,trivial,r⟩),eventually_all.mpr e] with z hz ht he
  obtain ⟨v,_,hv⟩ := hz
  obtain ⟨u,_,hw⟩ := ht
  have e : v = u := by
    apply Subtype.ext
    funext k
    exact (read_coordinate (a₃ := F) (φ := i) (y := z) v hv k).symm.trans
      ((congrArg (G.germValue z) (he k ⟨v,trivial,hv⟩ ⟨u,trivial,hw⟩)).trans
        (read_coordinate (a₃ := U) (φ := j) (y := z) u hw k))
  exact ⟨v,hv,(congrArg U.val.base e).trans hw⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
