module

public import ANNS.ChapterIII.SyncProjectedDrop

/-! # ANNS III.2.71–72. Selecting complete histories down to the smooth locus -/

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

def ProjectedRun : ℕ → {P U : LocRingSpC} → Sequence P U → Set P.space → Prop
  | 0,P,U,t,I => LocalBound P I 0 ∧ IsComplexManifold U ∧
      ∃ (φ : U ⟶ P) (g : LocallyRingedSpace.IsOpenImmersion φ.val),
        t = @Sequence.chart _ _ φ g ∧ I ⊆ range φ.val.base
  | n+1,P,U,t,I => LocalBound P I (n+1) ∧
      ∃ (X : LocRingSpC) (f : Sequence P X) (g : Sequence X U),
        t = f.comp g ∧ ProjectedDrop n f I ∧ ProjectedRun n g (f.proj.val.base ⁻¹' I)

theorem EmbeddingRun.project (v : EmbeddingRun n φ I) :
    ∃ t : Sequence P U, φ = t.proj ∧ ProjectedRun n t I := by
  induction n generalizing P with
  | zero =>
    obtain ⟨b,h,t,g⟩ := v
    exact ⟨.chart φ,rfl,b,g,φ,h,rfl,t⟩
  | succ n ih =>
    obtain ⟨b,_,_,_,rfl,x,t⟩ := v
    obtain ⟨f,rfl,u⟩ := x.project
    obtain ⟨g,rfl,w⟩ := ih t
    exact ⟨f.comp g,rfl,b,_,f,g,rfl,u,w⟩

namespace ProjectedRun

theorem forget (v : ProjectedRun n u₀ I) : EmbeddingRun n u₀.proj I := by
  induction n generalizing P with
  | zero =>
    obtain ⟨b,m,_,hj,rfl,x⟩ := v
    exact ⟨b,hj,x,m⟩
  | succ n ih =>
    obtain ⟨b,X,f,g,rfl,a,t⟩ := v
    exact ⟨b,X,f.proj,g.proj,rfl,a.forget,ih t⟩

theorem control (v : ProjectedRun n u₀ I) :
    Retains u₀.route I ∧ Within u₀.route (singular P) := by
  induction n generalizing P with
  | zero =>
    obtain ⟨_,_,_,_,rfl,t⟩ := v
    exact ⟨t,trivial⟩
  | succ n ih =>
    obtain ⟨_,_,_,_,rfl,a,t⟩ := v
    obtain ⟨l,c⟩ := ih t
    exact ⟨⟨a.control.1,l⟩,a.control.2.mono inter_subset_left,
      c.mono a.forget.singular_above⟩

theorem build (h : IsComplexSpace P) (hr : Reduced P) (c : IsCompact I) :
    ∃ (U : LocRingSpC) (t : Sequence P U) (n : ℕ), ProjectedRun n t I := by
  obtain ⟨U,φ,n,v⟩ := EmbeddingRun.compact h hr c
  obtain ⟨t,_,x⟩ := v.project
  exact ⟨U,t,n,x⟩

end ProjectedRun

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
