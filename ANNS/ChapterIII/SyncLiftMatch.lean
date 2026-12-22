module

public import ANNS.ChapterIII.SyncSheetMove

/-! # ANNS III.2.71–72. Point correspondence on the exceptional fibers by density -/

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
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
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
variable {p : A.carrierSpace ⟶ P} {q₀ : B.carrierSpace ⟶ Q}
    {p₁ : A₁.carrierSpace ⟶ U} {q₁ : B₁.carrierSpace ⟶ V}
    {x : A.carrierSpace.space} {y : B.carrierSpace.space}
    {x₁ : A₁.carrierSpace.space} {y₁ : B₁.carrierSpace.space}
    {c : SharedOpen A.carrierSpace B.carrierSpace}

theorem SharedOpen.Above.dense_match (e : z.Above φ ψ)
    (v : Modification.Over φ F) (h : Dense ((f₁ ≫ φ).val.base ⁻¹' Fᶜ))
    (s : ∀ x, z.Matches (φ.val.base (f₁.val.base x)) (ψ.val.base (g₁.val.base x)))
    (x : G.space) : e.upper.Matches (f₁.val.base x) (g₁.val.base x) := by
  have t : range g₁.val.base ⊆ range e.second.lift.val.base := by
    rw [e.second.full]
    rintro _ ⟨r,rfl⟩
    obtain ⟨y,_,k⟩ := s r
    exact ⟨y,k⟩
  let j := OpenLift.factor e.second.lift g₁ t
  have w : j ≫ e.second.lift = g₁ := OpenLift.factor_comp _ _ _
  let _ := v.source.hausdorff
  let f := j ≫ e.first.lift
  have l : f.val.base x = f₁.val.base x := by
    let l₁ : G.space → U.space := f.val.base
    let l₂ : G.space → U.space := f₁.val.base
    have cf : Continuous l₁ := f.val.base.hom.continuous
    have cg : Continuous l₂ := f₁.val.base.hom.continuous
    have hc := isClosed_eq cf cg
    refine closure_minimal ?_ hc (h x)
    intro r hr
    apply away_injective v (q := f.val.base r) (r := f₁.val.base r) hr
    obtain ⟨y,i,k⟩ := s r
    have b : e.down.val.base (j.val.base r) = y := by
      apply (embedding z.right).injective
      exact (e.second.point _).symm.trans
        ((congrArg ψ.val.base (map_comp _ _ w r)).trans k.symm)
    exact (e.first.point _).trans ((congrArg z.left.val.base b).trans i)
  exact ⟨j.val.base x,l,map_comp _ _ w x⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
