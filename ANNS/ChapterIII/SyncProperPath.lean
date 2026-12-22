module

public import ANNS.ChapterIII.SyncGuideCompare

/-! # ANNS III.2.71–72. Reduced strict transforms with centers of order at least two -/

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

def ProperPath : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} →
    Route π k → FiniteIdeal R → FiniteIdeal T → Prop
  | _,_,_,_,@Route.chart _ _ i _,A,C => C = A.pull i
  | _,_,_,_,@Route.blow _ _ _ Z v,A,C => Z ⊆ locus A.ideal 2 ∧ C = A.properTransform v
  | _,_,_,_,@Route.comp _ _ _ _ _ _ _ r t,A,C => ∃ D, ProperPath r A D ∧ ProperPath t D C

namespace ProperPath

theorem chart (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    ProperPath (.chart i) A (A.pull i) := rfl

theorem blow (v : Stage π Z) (p : Z ⊆ locus A.ideal 2) :
    ProperPath (.blow v) A (A.properTransform v) := ⟨p,rfl⟩

theorem comp (v : ProperPath r A C) (w : ProperPath t C A₂) :
    ProperPath (r.comp t) A A₂ := ⟨C,v,w⟩

theorem space (v : ProperPath r A C) (p : PresentationOfSize A m) :
    PresentationOfSize C m := by
  induction r with
  | chart i => exact (show C = A.pull i from v).symm ▸ p.pull i
  | blow b => exact v.2.symm ▸ p.proper b
  | comp r t ih it =>
    obtain ⟨_,l,q⟩ := v
    exact it q (ih l p)

theorem keeps (v : ProperPath r A C) (e : Γ.Generated)
    (h : IsComplexManifold R) (g : Γ.Keeps A) (q : r.Invariant Γ) :
    (Γ.carry π).Keeps C := by
  induction r with
  | chart i =>
    rw [show C = A.pull i from v]
    exact Comparisons.Keeps.pull g e (.chart i)
  | blow b =>
    rw [v.2]
    exact Comparisons.Keeps.proper g e b q
  | comp r t ih it =>
    obtain ⟨_,l,u⟩ := v
    rw [← Comparisons.carry_comp]
    exact it u (Route.Invariant.generated q.1 e h) (r.manifold h) (ih l e h g q.1) q.2

end ProperPath

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
