module

public import ANNS.ChapterIII.SyncTraceLift

/-! # ANNS III.2.71–72. Lifted pairs with specified images in the target resolution -/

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

theorem SheetMove.locate (v : SheetMove π φ p p₁) (u : SheetMove ρ ψ q₀ q₁)
    (d : w.Above π ρ) (e : z.Above φ ψ)
    (a : d.upper.left.val.base ⁻¹' A₁.ideal.support =
      d.upper.right.val.base ⁻¹' B₁.ideal.support)
    (t : Traces d.upper p₁ q₁ e.upper)
    (s : w.Matches (A.embed.val.base (v.down.val.base x₁))
      (B.embed.val.base (u.down.val.base y₁)))
    (m : e.upper.Matches (p₁.val.base x₁) (q₁.val.base y₁)) :
    d.upper.Matches (A₁.embed.val.base x₁) (B₁.embed.val.base y₁) := by
  obtain ⟨o,x,y⟩ := s
  obtain ⟨r,hr⟩ := d.first.above (x := A₁.embed.val.base x₁)
    ⟨o,x.trans (map_comp _ _ v.embed x₁)⟩
  have l : d.down.val.base r = o :=
    (embedding w.left).injective ((d.first.point r).symm.trans
      ((congrArg π.val.base hr).trans ((map_comp _ _ v.embed x₁).symm.trans x.symm)))
  have b : r ∈ d.upper.right.val.base ⁻¹' B₁.ideal.support := by
    rw [← a,mem_preimage]
    change d.first.lift.val.base r ∈ A₁.ideal.support
    rw [hr]
    exact A₁.embed_range.le ⟨_,rfl⟩
  obtain ⟨y',hy⟩ := B₁.embed_range.ge b
  have h : y' = y₁ := by
    apply u.unique _ ((t x₁ y' ⟨r,hr,hy.symm⟩).unique m)
    apply B.embed_inj
    exact (map_comp _ _ u.embed y').trans ((congrArg ρ.val.base hy).trans
      ((d.second.point r).trans ((congrArg w.right.val.base l).trans y)))
  exact ⟨r,hr,hy.symm.trans (congrArg B₁.embed.val.base h)⟩

theorem SheetLink.lift {a₁ : Pairs T L} (c : SheetLink a p q₀ z)
    (v : SheetMove π φ p p₁) (u : SheetMove ρ ψ q₀ q₁)
    (e : z.Above φ ψ)
    (b : Modification.Over φ F) (h : Dense ((p₁ ≫ φ).val.base ⁻¹' Fᶜ))
    (m : IsComplexManifold T) (k : a₁.Keeps A₁ B₁)
    (f : ∀ w : SharedOpen R S, a.relates w.left w.right →
      ∃ d : w.Above π ρ, a₁.relates d.upper.left d.upper.right) :
    SheetLink a₁ p₁ q₁ e.upper := by
  intro x y l hx hy
  obtain ⟨w,r,t,i⟩ := c _ _ (v.lower_pair u e l) (v.carries hx) (u.carries hy)
  obtain ⟨d,g⟩ := f w r
  have s := k.support g
  have t₁ := t.lift v u d e b h m s
  exact ⟨d.upper,g,t₁,v.locate u d e s t₁ i l⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
