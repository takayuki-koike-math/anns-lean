module

public import ANNS.ChapterIII.SyncProfileCompare

/-! # ANNS III.2.71–72. Histories of improvements retaining the full target at every restriction -/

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

def ProfileSolves (m : ℕ) (Γ : Comparisons R) (A : FiniteIdeal R) (K : Set R.space) :=
  ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k) (C : FiniteIdeal T) (d : ℕ),
    ProfileChain m d A r C ∧ Retains r K ∧ r.Invariant Γ

namespace ProfileSolves

theorem narrow (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (v : K ⊆ range i.val.base)
    (s : ProfileSolves m (Γ.carry i) (A.pull i) (i.val.base ⁻¹' K)) :
    ProfileSolves m Γ A K := by
  obtain ⟨N,τ,k,r,C,d,z,e,q⟩ := s
  exact ⟨N,τ ≫ i,0+k,(Route.chart i).comp r,C,d+1,.narrow i z,⟨v,e⟩,trivial,q⟩

theorem improve (x : Improvement m H₀ A r C) (p : Retains r K) (q : r.Invariant Γ)
    (s : ProfileSolves m (Γ.carry π) C (π.val.base ⁻¹' K)) : ProfileSolves m Γ A K := by
  obtain ⟨N,τ,l,t,D,d,z,e,v⟩ := s
  exact ⟨N,τ ≫ π,k+l,r.comp t,D,d+1,.improve x z,p.comp e,Route.Invariant.comp q v⟩

theorem done (m : ℕ) (Γ : Comparisons R) (h : IsComplexManifold R)
    (e : locus A.ideal 2 ⊆ Kᶜ) : ProfileSolves m Γ A K := by
  let U : Opens R.space := ⟨_,(analytic_closed (analytic_locus h A.finite 2)).isOpen_compl⟩
  let i := inclusion R U
  have u : K ⊆ range i.val.base := by
    rw [OpenLift.incl_range]
    exact fun _ t v => e v t
  apply narrow i u
  have w : locus (A.pull i).ideal 2 = ∅ := by
    rw [FiniteIdeal.locus_pull]
    exact eq_empty_iff_forall_notMem.mpr fun y hy => y.property hy
  exact ⟨_,𝟙 _,0,idle _,_,0,.stop w,fun x _ => ⟨x,rfl⟩,trivial⟩

end ProfileSolves

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
