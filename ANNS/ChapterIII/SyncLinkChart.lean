module

public import ANNS.ChapterIII.SyncLinkLift

/-! # ANNS III.2.71–72. Shrinking an ambient chart while retaining a prescribed common target -/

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

theorem SheetLink.chart (c : SheetLink a p q₀ z)
    (v : SheetMove π φ p p₁)
    [LocallyRingedSpace.IsOpenImmersion π.val]
    [LocallyRingedSpace.IsOpenImmersion φ.val]
    (h : range z.left.val.base ⊆ range φ.val.base) :
    ∃ e : z.Above φ (𝟙 Q), SheetLink (a.left π) p₁ q₀ e.upper := by
  obtain ⟨s⟩ := SharedOpen.factor z.left φ h
  let e : z.Above φ (𝟙 Q) := ⟨_,𝟙 _,s,SharedOpen.unchanged z.right⟩
  refine ⟨e,?_⟩
  intro x y m hx hy
  obtain ⟨w,r,t,u,l,k⟩ := c _ _ (v.lower_pair (SheetMove.stay q₀) e m) (v.carries hx) hy
  obtain ⟨N,i,⟨d⟩⟩ := inverse_image π w.left
  let _ := open_square_other d
  let b : SharedOpen T S := ⟨_,i,d.lift ≫ w.right,open_square_other d,comp_open _ _⟩
  refine ⟨b,?_,?_,?_⟩
  · change a.relates (i ≫ π) (d.lift ≫ w.right)
    rw [← d.comm]
    exact a.precomp r d.lift
  · rintro x' y' ⟨o,ho,hy'⟩
    obtain ⟨u',hu,ht⟩ := t (v.down.val.base x') y'
      ⟨d.lift.val.base o,(d.point o).trans
        ((congrArg π.val.base ho).trans (map_comp _ _ v.embed x').symm),hy'⟩
    exact ⟨u',(embedding φ).injective ((s.point u').trans
      (hu.trans (map_comp _ _ v.comm x').symm)),ht⟩
  · obtain ⟨o,ho⟩ := d.above (x := u) ⟨_,(l.trans (map_comp _ _ v.embed x)).symm⟩
    have hi := (embedding π).injective ((d.point o).symm.trans
      ((congrArg w.left.val.base ho).trans (l.trans (map_comp _ _ v.embed x))))
    exact ⟨o,hi,(congrArg w.right.val.base ho).trans k⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
