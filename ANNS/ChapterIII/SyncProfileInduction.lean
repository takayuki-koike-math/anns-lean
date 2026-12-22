module

public import ANNS.ChapterIII.SyncProfileSolve

/-! # ANNS III.2.71–72. Well-founded iteration with a common cutoff in each dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1630000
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
open Samuel MinimalAmbient ANNS.ChapterIII.ComplexTangent
open LocalCoordinates SurfaceDescent SurfaceDescent.Curve
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
    {H₀ : ℕ → ℕ} {c₀ k₀ : ℕ} {x : R.space} {y : T.space}
    {M₁ : FiniteIdeal S} {N₁ : FiniteIdeal T}
variable {b : Band A m H₀ k₀} {c : Band B m H₀ k₀}
    {ε : LocalRing T y} {E₁ F₁ : FiniteIdeal T}
variable {J₀ : FiniteIdeal R} {C₀ : FiniteIdeal T} {D₀ : FiniteIdeal L}
    {A₂ : FiniteIdeal N} {B₂ : FiniteIdeal Q}
variable {H₂ : ℕ → ℕ} {d₁ d₂ : ℕ}

def ProfileGoal (m : ℕ) (H₀ : ℕ → ℕ) : Prop :=
  ∀ {R : LocRingSpC} {A : FiniteIdeal R} {Γ : Comparisons R} {K : Set R.space},
    PresentationOfSize A m → Γ.Generated → Γ.Keeps A → IsCompact K →
    K ⊆ {x | Samuel.AtLeast (ranks A x) H₀} → ProfileSolves m Γ A K

theorem profile_goal (v : Realized (Fin m) H₀) : ProfileGoal m H₀ := by
  refine Realized.induction (C := ProfileGoal m) v ?_
  intro H₀ _ ih R A Γ K p g f c l
  by_cases q : locus A.ideal 2 ⊆ Kᶜ
  · exact .done m Γ p.manifold q
  obtain ⟨x,hx,t⟩ := not_subset.mp q
  have u₀ := first_zero p (l (not_not.mp t)) hx
  let U : Opens R.space := ⟨_,lower_open p H₀⟩
  let i := inclusion R U
  have z : K ⊆ range i.val.base := by rw [OpenLift.incl_range]; exact l
  apply ProfileSolves.narrow i z
  have b : Band (A.pull i) m H₀ (depth m H₀) := by
    refine ⟨p.pull i,?_,depth_window _ _⟩
    intro y
    rw [ranks_pull A p.manifold]
    exact y.property
  obtain ⟨T,π,k,r,C,y,h,a,s,g₁,f₁,c₁,l₁⟩ := b.resolve (g.chart i)
    (Comparisons.Keeps.pull f g (.chart i)) (compact_preimage_open i z c) u₀
  apply ProfileSolves.improve (show Improvement m H₀ _ r C from ⟨b,u₀,y,a⟩)
    h.retains h.invariant
  by_cases j : (π.val.base ⁻¹' (i.val.base ⁻¹' K)).Nonempty
  · obtain ⟨H₂,v₂,l₂,y,_,e⟩ := Samuel.minimum s c₁ j
    exact ih H₂ v₂ (e ▸ l₁ y) s g₁ f₁ c₁ l₂
  · exact .done m _ s.manifold fun y _ hy => j ⟨y,hy⟩

theorem solve_profile (p : PresentationOfSize A m) (g : Γ.Generated)
    (e : Γ.Keeps A) (c : IsCompact K) : ProfileSolves m Γ A K := by
  by_cases j : K.Nonempty
  · obtain ⟨_,v,l,_⟩ := Samuel.minimum p c j
    exact profile_goal v p g e c l
  · exact .done m Γ p.manifold fun y _ hy => j ⟨y,hy⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
