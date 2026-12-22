module

public import ANNS.ChapterIII.SyncAlignResolve

/-! # ANNS III.2.71–72. Descent with coverage required only at the marked points of the target -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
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
    {ℬ : Bridges R P} {ℭ : Bridges S Q}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : ι → Set S.space} {𝒞 : ι → Set G.space}
    {Γ : Comparisons R} {Δ : Comparisons S}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {p : P ⟶ R} {q₀ : Q ⟶ S} {hP : IsComplexManifold P} {hQ : IsComplexManifold Q}
    {ℬ₁ : Bridges T U} {ℭ₁ : Bridges L V}
variable {x : ChartData n R P} {y : ChartData n S Q}
    {x₁ : ChartData n T U} {y₁ : ChartData n L V}
variable {d₁ : Problem R} {d₂ : Problem P} {Λ : Comparisons P}
    {Y₀ : Set P.space} {Z₀ : Set R.space}

theorem Descended.resolve (v : ℬ.Aligned Γ Λ A P₀ n)
    (h : IsComplexManifold R) (z : Labelled P F) (g : Γ.Generated) (w : Γ.Keeps A)
    (c : ℬ.Covers (locus A.ideal (n+1) ∩ K))
    (m : ℬ.MapsInto Z F) (y : ℬ.MapsInto K Y₀)
    (u : History Λ hP F Y₀ t) (e : t.Ends P₀ (n+1) ∅) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k),
      Descended ℬ A n t r ∧ r.Ends A (n+1) ∅ ∧ History Γ h Z K r := by
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 P : P ⟶ P).val := iso_open (Iso.refl P)
  have j : Y₀ ⊆ range (𝟙 P : P ⟶ P).val.base := fun x _ => ⟨x,rfl⟩
  obtain ⟨T,i,hi,hk,b⟩ := c.shrink (analytic_closed (analytic_locus h A.finite _)) y (𝟙 P) j
  have p := v.chart i (𝟙 P)
  rw [Comparisons.carry_id,FiniteIdeal.pull_id] at p
  have d : (ℬ.above i (𝟙 P)).Covers (locus (A.pull i).ideal (n+1)) := by
    rwa [FiniteIdeal.locus_pull]
  let x := ChartData.start ℬ A h i d
  let d₁ : Problem T := ⟨Γ.carry i,OpenRestriction.manifold i h,
    i.val.base ⁻¹' Z,i.val.base ⁻¹' K,A.pull i⟩
  let d₂ : Problem P := ⟨Λ,hP,F,Y₀,P₀⟩
  have l : x.Aligned d₁ d₂ :=
    ⟨rfl,g.chart i,w.pull g (.chart i),p,m.above i (𝟙 P),y.above i (𝟙 P)⟩
  obtain ⟨N,τ,k,r,x₁,a,f,t₁⟩ := l.resolve (t := t) z u e
  refine ⟨N,τ ≫ i,0+k,(Route.chart i).comp r,.make h d a,ends_comp (Route.chart_follow A _ i) f,?_⟩
  apply (History.chart i hk).comp
  rw [Route.boundary_chart]
  exact t₁

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
