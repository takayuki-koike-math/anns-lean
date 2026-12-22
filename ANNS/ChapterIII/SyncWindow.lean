module

public import ANNS.ChapterIII.SyncMethod

/-! # ANNS III.2.71–72. Prepending independently chosen open neighbourhoods -/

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
variable {R S T L G N Q P : LocRingSpC} {n m k d l : ℕ} {ι σ : Type}
variable {π : T ⟶ R} {ρ : L ⟶ S} {τ : N ⟶ T} {θ : Q ⟶ L}
variable {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ T} {g : G ⟶ L} {q : P ⟶ G}
variable {Z K U : Set R.space} {W E V : Set S.space} {X : Set T.space} {Y : Set L.space}
variable {A M : FiniteIdeal R} {B H₁ : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L}
variable {r : Route π k} {s : Route ρ l} {t : Route τ d} {u : Route θ m}
variable {F : ι → Set R.space} {H : ι → Set S.space}
variable {a : Pairs R S}
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {γ : List (Set T.space)} {δ : List (Set L.space)}
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {y : IsComplexManifold S}
variable {P₁ P₂ : Method}

namespace Method

inductive OnOpen (P₁ : Method) : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} →
    List (Set R.space) → FiniteIdeal R → ℕ → Route π k → Prop
  | make {R T N : LocRingSpC} {α : List (Set R.space)} {A : FiniteIdeal R} {m k : ℕ}
      (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val] {τ : N ⟶ T} {r : Route τ k}
      (x : P₁.Run (record (.chart π) α) (A.pull π) m r) :
      OnOpen P₁ α A m ((Route.chart π).comp r)

def window (P₁ : Method) : Method where
  accepts := OnOpen P₁

theorem Agrees.window (v : P₁.Agrees P₂) : P₁.window.Agrees P₂.window := by
  constructor
  intro R S T L π ρ k l m α β A B r s a x y hm p f e
  have x₀ : OnOpen P₁ α A m r := x.rule
  have y₀ : OnOpen P₂ β B m s := y.rule
  cases x₀ with
  | make i u =>
    cases y₀ with
    | make j t =>
      exact .comp (.charts a i j)
        (v.compare u t hm (p.charts i j) (f.pull p.forward i (.chart j))
          (e.pull p.forward i (.chart j)))

theorem Solves.window (h : IsComplexManifold R)
    (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val]
    (g : Γ.Generated) (q : OrderedBoundary Γ α) (l : K ⊆ range π.val.base)
    (v : P₁.Solves (Γ.carry π) (OpenRestriction.manifold π h) (record (.chart π) α)
      (A.pull π) m (π.val.base ⁻¹' K)) :
    P₁.window.Solves Γ h α A m K := by
  obtain ⟨N,τ,k,r,x,b⟩ := v
  refine ⟨N,τ ≫ π,0+k,(Route.chart π).comp r,⟨h,?_,OnOpen.make π x⟩,?_⟩
  · exact ends_comp (Route.chart_follow A m π) x.ends
  exact (History.chart π l).join g q b

end Method

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
