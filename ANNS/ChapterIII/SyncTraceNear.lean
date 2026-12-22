module

public import ANNS.ChapterIII.SyncTraces

/-! # ANNS III.2.71–72. Equality of the reduced ideals near a shared minimal embedding -/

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

theorem align_both {u : c.base.space} {v : w.base.space}
    (e : ∀ r, z.Matches (p.val.base (c.left.val.base r)) (q₀.val.base (c.right.val.base r)))
    (l : w.left.val.base v = A.embed.val.base (c.left.val.base u))
    (k : w.right.val.base v = B.embed.val.base (c.right.val.base u))
    (t : ∀ᶠ r in 𝓝 u, w.Matches (A.embed.val.base (c.left.val.base r))
      (B.embed.val.base (c.right.val.base r))) :
    ∀ᶠ r in 𝓝 v, (w.left.val.base r ∈ A.ideal.support ↔ w.right.val.base r ∈ B.ideal.support) ∧
      ∀ x y, w.left.val.base r = A.embed.val.base x →
        w.right.val.base r = B.embed.val.base y → z.Matches (p.val.base x) (q₀.val.base y) := by
  have f := align_near (c := c.flip) (w := w.flip) (p := q₀) (q₀ := p)
    (u := u) (v := v) (fun r => SharedOpen.flip_matches.mpr (e r)) k
      (t.mono fun _ j => SharedOpen.flip_matches.mpr j)
  filter_upwards [align_near (c := c) (w := w) (u := u) (v := v) e l t,f] with r hr ht
  refine ⟨⟨fun hx => ?_,fun hy => ?_⟩,fun x y a b => ?_⟩
  · obtain ⟨x,hx⟩ := A.embed_range.ge hx
    obtain ⟨y,hy,_⟩ := hr x hx.symm
    exact B.embed_range.le ⟨y,hy.symm⟩
  · obtain ⟨y,hy⟩ := B.embed_range.ge hy
    obtain ⟨x,hx,_⟩ := ht y hy.symm
    exact A.embed_range.le ⟨x,hx.symm⟩
  · obtain ⟨y',hy,f⟩ := hr x a
    have d := B.embed_inj (hy.symm.trans b)
    exact d ▸ f

theorem initial_link (a : PresentationOfSize A (n+1)) (b : PresentationOfSize B (n+1))
    (d : OpenSheets p) (e : OpenSheets q₀) (z : SharedOpen P Q) :
    SheetLink (sameIdeal A B) p q₀ z := by
  intro x y h hx hy
  obtain ⟨c,⟨u,rfl,rfl⟩,l⟩ := SharedOpen.on_sheets d e h
  have a₁ := on_sheet (φ₀ := c.left) (y := u) a.reduced hx
  have b₁ := on_sheet (φ₀ := c.right) (y := u) b.reduced hy
  obtain ⟨w,t⟩ := paired_minimal a₁ b₁ (a.pure _) (b.pure _) a.manifold b.manifold
  obtain ⟨v,i,j⟩ := t.self_of_nhds
  have f := align_both (c := c) (w := w) (u := u) (v := v) l i j t
  obtain ⟨E,r,he,hv⟩ := mem_nhds_iff.mp f
  let q := inclusion w.base ⟨E,he⟩
  let _ := comp_open q w.left
  let _ := comp_open q w.right
  refine ⟨⟨_,q ≫ w.left,q ≫ w.right,comp_open _ _,comp_open _ _⟩,
    sameIdeal.of_support (i := q ≫ w.left) (j := q ≫ w.right) a b
      (Set.ext fun y => (r y.property).1),?_,⟨⟨v,hv⟩,i,j⟩⟩
  rintro x y ⟨s,k,m⟩
  exact (r s.property).2 x y k m

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
