module

public import ANNS.ChapterIII.SyncResolutionRun

/-! # ANNS III.2.71–72. The final principalization respects the same ordered comparison -/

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
variable {α : SheetPresentation n R P} {β : SheetPresentation n S Q}
    {α₁ : SheetPresentation n T U} {β₁ : SheetPresentation n L V}
    {α₂ : SheetPresentation n N X} {β₂ : SheetPresentation n O Y}
    {I : Set P.space} {J₀ : Set Q.space}
variable {u₀ : Sequence P U} {v₀ : Sequence Q V}
    {u₂ : Sequence U X} {v₂ : Sequence V Y}

theorem SharedOpen.Above.singular_pull {A : FiniteIdeal U} {B : FiniteIdeal V}
    (e : z.Above φ ψ) (h : A.ideal = extendIdeal φ (singularIdeal P))
    (g : B.ideal = extendIdeal ψ (singularIdeal Q)) :
    A.pull e.upper.left = B.pull e.upper.right := by
  have t : extendIdeal e.first.lift A.ideal = extendIdeal e.second.lift B.ideal := by
    rw [h,g,← extend_comp,← extend_comp,e.first.comm,e.second.comm,
      extend_comp,extend_comp,singular_ideal_pull z.left,singular_ideal_pull z.right]
  exact FiniteIdeal.ext fun x => congrArg (fun F : DefiningIdeal e.top => F.atPoint x) t

namespace ResolutionRun

theorem principal (v : ResolutionRun u₀ I) : Principalized (singularIdeal P) u₀.proj := by
  obtain ⟨_,p,q,_,_,_,rfl,_,e,t⟩ := v
  have d := t.principal
  rw [e] at d
  change Principalized (singularIdeal P) (q.proj ≫ p.proj)
  refine ⟨?_,?_⟩
  · rw [extend_comp]
    exact d.invertible
  have g := d.normal
  rw [extend_support] at g
  exact g

theorem compare (v : ResolutionRun u₀ I) (u : ResolutionRun v₀ J₀)
    (f : z.FitsIn I J₀) : Nonempty (z.Above u₀.proj v₀.proj) ∧ Stagewise z u₀.route v₀.route := by
  obtain ⟨_,_,_,_,_,_,rfl,a,e,t⟩ := v
  obtain ⟨_,_,_,_,_,_,rfl,b,g,s⟩ := u
  obtain ⟨o⟩ := a.forget.compare b.forget f
  have h := o.singular_pull e g
  obtain ⟨d⟩ := t.shared s (o.fits f) h
  exact ⟨⟨o.comp d⟩,(a.compare b f).comp o (t.stagewise s (o.fits f) h)⟩

end ResolutionRun

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
