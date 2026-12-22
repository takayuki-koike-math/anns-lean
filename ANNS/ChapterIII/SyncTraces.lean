module

public import ANNS.ChapterIII.SyncOpenSheetsPair

/-! # ANNS III.2.71–72. Comparisons preserving the projections of both sheets -/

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

def Traces (w : SharedOpen R S) (p : A.carrierSpace ⟶ P) (q₀ : B.carrierSpace ⟶ Q)
    (z : SharedOpen P Q) :=
  ∀ x y, w.Matches (A.embed.val.base x) (B.embed.val.base y) →
    z.Matches (p.val.base x) (q₀.val.base y)

def SheetLink (a : Pairs R S) (p : A.carrierSpace ⟶ P) (q₀ : B.carrierSpace ⟶ Q)
    (z : SharedOpen P Q) :=
  ∀ x y, z.Matches (p.val.base x) (q₀.val.base y) →
    A.embed.val.base x ∈ locus A.ideal 2 → B.embed.val.base y ∈ locus B.ideal 2 →
    ∃ w : SharedOpen R S, a.relates w.left w.right ∧ Traces w p q₀ z ∧
      w.Matches (A.embed.val.base x) (B.embed.val.base y)

theorem Traces.flip (t : Traces w p q₀ z) : Traces w.flip q₀ p z.flip :=
  fun x y e => SharedOpen.flip_matches.mpr (t y x (SharedOpen.flip_matches.mp e))

theorem SheetLink.flip (t : SheetLink a p q₀ z) : SheetLink a.flip q₀ p z.flip := by
  intro y x e hy hx
  obtain ⟨w,r,v,h⟩ := t x y (SharedOpen.flip_matches.mp e) hx hy
  exact ⟨w.flip,r,v.flip,SharedOpen.flip_matches.mpr h⟩

theorem align_near {u : c.base.space} {v : w.base.space}
    (e : ∀ r, z.Matches (p.val.base (c.left.val.base r)) (q₀.val.base (c.right.val.base r)))
    (l : w.left.val.base v = A.embed.val.base (c.left.val.base u))
    (t : ∀ᶠ r in 𝓝 u, w.Matches (A.embed.val.base (c.left.val.base r))
      (B.embed.val.base (c.right.val.base r))) :
    ∀ᶠ r in 𝓝 v, ∀ x, w.left.val.base r = A.embed.val.base x →
      ∃ y, w.right.val.base r = B.embed.val.base y ∧ z.Matches (p.val.base x) (q₀.val.base y) := by
  obtain ⟨V,b,hv,hu⟩ := mem_nhds_iff.mp t
  let D := c.left.val.base '' V
  have ho : IsOpen D := c.lOpen.base_open.isOpenMap _ hv
  let F := A.embed.val.base '' Dᶜ
  have hc : IsClosed F :=
    (vanishing R A.ideal.support).presentation.closed.isClosedMap _ ho.isClosed_compl
  have a : v ∈ w.left.val.base ⁻¹' Fᶜ := by
    rintro ⟨x,hx,k⟩
    have r : x = c.left.val.base u := A.embed_inj (k.trans l)
    exact hx ⟨u,hu,r.symm⟩
  filter_upwards [(hc.isOpen_compl.preimage w.left.val.base.hom.continuous).mem_nhds a] with r hr
  intro x hx
  have g : x ∈ D := by
    by_contra m
    exact hr ⟨x,m,hx.symm⟩
  obtain ⟨q,hq,rfl⟩ := g
  obtain ⟨s,hs,k⟩ := b hq
  have d : s = r := (embedding w.left).injective (hs.trans hx.symm)
  exact ⟨c.right.val.base q,(congrArg w.right.val.base d).symm.trans k,e q⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
