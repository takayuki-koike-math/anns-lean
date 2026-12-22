module

public import ANNS.ChapterIII.SyncProjectedOrder

/-! # ANNS III.2.71–72. A single history for smoothing and total principalization -/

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

/-- A smoothing history followed by principalization of the pullback of
the original singular ideal, both retaining the full prescribed set. -/
def ResolutionRun (u : Sequence P U) (I : Set P.space) : Prop :=
  ∃ (T : LocRingSpC) (p : Sequence P T) (q : Sequence T U)
    (n : ℕ) (h : IsComplexManifold T) (A : FiniteIdeal T), u = p.comp q ∧
    ProjectedRun n p I ∧ A.ideal = extendIdeal p.proj (singularIdeal P) ∧
    PrincipalRun h A (p.proj.val.base ⁻¹' I) q.route

namespace ResolutionRun

theorem build (h : IsComplexSpace P) (hr : Reduced P) (c : IsCompact I) :
    ∃ (U : LocRingSpC) (u : Sequence P U), ResolutionRun u I := by
  obtain ⟨T,p,n,v⟩ := ProjectedRun.build h hr c
  have g := v.forget.route.1
  have s := extend_coherent p.proj (example_2_31_i g) (singular_coherent h)
  let A : FiniteIdeal T := ⟨_,s.1⟩
  have z : Dense A.ideal.supportᶜ := by
    change Dense (extendIdeal p.proj (singularIdeal P)).supportᶜ
    rw [extend_support,singular_support h,← preimage_compl]
    exact p.route.preimage_dense (dense_outside h hr)
  obtain ⟨U,q,l,r,x⟩ := PrincipalRun.build g (v.control.1.compact c) z
  let a : Sequence T U := ⟨q,l,r⟩
  exact ⟨U,p.comp a,T,p,a,n,g,A,rfl,v,rfl,x⟩

theorem smooth (v : ResolutionRun u₀ I) : IsComplexManifold U := by
  obtain ⟨_,_,q,_,h,_,rfl,_⟩ := v
  exact q.route.manifold h

theorem control (v : ResolutionRun u₀ I) (h : IsComplexSpace P) :
    Retains u₀.route I ∧ Within u₀.route (singular P) := by
  obtain ⟨_,_,_,_,_,_,rfl,u,e,t⟩ := v
  have b := t.within
  rw [e,extend_support,singular_support h] at b
  exact ⟨⟨u.control.1,t.history.retains⟩,u.control.2,b⟩

end ResolutionRun

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
