module

public import ANNS.ChapterIII.SyncLiftMatch

/-! # ANNS III.2.71–72. Transfer of projection data across different ambient blowups -/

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

theorem Traces.lift (t : Traces w p q₀ z)
    (v : SheetMove π φ p p₁) (u : SheetMove ρ ψ q₀ q₁)
    (d : w.Above π ρ) (e : z.Above φ ψ)
    (b : Modification.Over φ F) (h : Dense ((p₁ ≫ φ).val.base ⁻¹' Fᶜ))
    (m : IsComplexManifold T)
    (a : d.upper.left.val.base ⁻¹' A₁.ideal.support =
      d.upper.right.val.base ⁻¹' B₁.ideal.support) :
    Traces d.upper p₁ q₁ e.upper := by
  obtain ⟨N,k,⟨s⟩⟩ := inverse_image d.upper.left A₁.embed
  have i : range (k ≫ d.upper.right).val.base ⊆ B₁.ideal.support := by
    rintro _ ⟨r,rfl⟩
    change k.val.base r ∈ d.upper.right.val.base ⁻¹' B₁.ideal.support
    rw [← a,mem_preimage,← s.point]
    exact A₁.embed_range.le ⟨_,rfl⟩
  obtain ⟨f,hf,_⟩ := StrictBlowup.through (vanishing L B₁.ideal.support).presentation
    B₁.embed_range (space_out s.lift (A₁.carrier_complex m))
    (ReducedFunctions.reduced_open s.lift (A₁.carrier_reduced m)) (k ≫ d.upper.right) i
  have g (r : N.space) : z.Matches (φ.val.base (p₁.val.base (s.lift.val.base r)))
      (ψ.val.base (q₁.val.base (f.val.base r))) := by
    rw [map_comp _ _ v.comm,map_comp _ _ u.comm]
    apply t (v.down.val.base (s.lift.val.base r)) (u.down.val.base (f.val.base r))
    rw [map_comp _ _ v.embed,map_comp _ _ u.embed]
    exact d.lower ⟨k.val.base r,(s.point r).symm,(map_comp _ _ hf r).symm⟩
  rintro x y ⟨r,hx,hy⟩
  obtain ⟨o,rfl⟩ := s.above (x := x) ⟨r,hx⟩
  have l : k.val.base o = r :=
    (embedding d.upper.left).injective ((s.point o).symm.trans hx.symm)
  have j : f.val.base o = y :=
    B₁.embed_inj ((map_comp _ _ hf o).trans ((congrArg d.upper.right.val.base l).trans hy))
  rw [← j]
  exact e.dense_match (f₁ := s.lift ≫ p₁) (g₁ := f ≫ q₁) b
    (h.preimage s.immersion.base_open.isOpenMap) g o

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
