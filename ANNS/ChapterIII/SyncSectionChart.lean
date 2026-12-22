module

public import ANNS.ChapterIII.SyncSection

/-! # ANNS III.2.71–72. Restricting the ambient problem above a prescribed chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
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
variable {M A C : FiniteIdeal R} {B D H₁ : FiniteIdeal S}
    {M₁ A₁ C₁ : FiniteIdeal T} {B₁ D₁ H₂ : FiniteIdeal L}
    {i : G ⟶ R} {j : G ⟶ S} {l₁ : J ⟶ M.ideal.object} {l₂ : J ⟶ H₁.ideal.object}
    {f : M.ideal.object ⟶ P} {g : H₁.ideal.object ⟶ Q}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
variable {x : SliceData R P} {y : SliceData S Q}
    {x₁ : SliceData T U} {y₁ : SliceData L V}
attribute [local instance] SliceData.immersion
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : σ → Set S.space}
    {Γ : Comparisons R} {Δ : Comparisons S} {P₁ P₂ : Method}
open Nat (factorial factorial_pos)
variable {p : Problem R} {q : Problem P} {J₀ : FiniteIdeal P} {Λ : Comparisons P} {Y₀ : Set P.space}

namespace SliceData

theorem SectionOf.chart (v : SectionOf n x p q) (φ : U ⟶ P)
    [LocallyRingedSpace.IsOpenImmersion φ.val] (e : q.target ⊆ range φ.val.base) :
    (sectionOf n).Realizes (n+1) x p q (.chart φ) (q.ideal.pull φ) := by
  obtain ⟨C,c,he⟩ := v.coefficients
  obtain ⟨ι,_,ℱ,u,hz,hw⟩ := v.axes
  obtain ⟨V,hV,a,j,hj,ha,eq⟩ := narrow_slice φ (v.target.trans (preimage_mono e))
  let i := inclusion R V
  let x₁ : SliceData (R.restrict V) U := ⟨x.equation.pull i,j,hj⟩
  refine ⟨_,i,0,.chart i,x₁,p.ideal.pull i,
    Lifts.chart (D := rule) (π := i) (φ := φ) ⟨⟨a,ha,eq⟩,rfl⟩,
    ⟨History.chart i (by dsimp only [i]; rwa [OpenLift.incl_range]),rfl⟩,?_⟩
  rw [Problem.up_chart,Problem.up_chart]
  refine ⟨⟨_,c.restrict i,?_⟩,⟨ι,inferInstance,inverse i ℱ,u.augmented_restrict i,?_,?_⟩,
    slice_preimage ha eq v.target,Comparisons.Generated.chart v.generated i,
    Comparisons.Keeps.pull v.keeps v.generated (.chart i),
    Marked.Linked.carry v.linked v.generated (.chart i) ha eq⟩
  · dsimp only [x₁]
    rw [← FiniteIdeal.pull_comp,← FiniteIdeal.pull_comp,eq,← ha,
      FiniteIdeal.pull_comp,FiniteIdeal.pull_comp,he]
  · dsimp only [x₁]
    rw [hz,preimage_union,FiniteIdeal.support_pull,selected_inverse]
  · dsimp only [x₁]
    rw [selected_inverse]
    exact slice_preimage ha eq hw

end SliceData

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
