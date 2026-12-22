module

public import ANNS.ChapterIII.SyncProjectCompare

/-! # ANNS III.2.71–72. Stagewise comparison through one embedding dimension -/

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

def ProjectedDrop (n : ℕ) (t : Sequence P U) (I : Set P.space) : Prop :=
  ∃ (R T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k) (d : ℕ)
    (X : LocRingSpC) (j : X ⟶ P) (g : Sequence X U)
    (α : SheetPresentation n R X) (α₁ : SheetPresentation n T U)
    (hj : LocallyRingedSpace.IsOpenImmersion j.val), I ⊆ range j.val.base ∧
      t = (@Sequence.chart _ _ j hj).comp g ∧
      ProfileChain (n+1) d α.ideal r α₁.ideal ∧ Projected r g α α₁ (j.val.base ⁻¹' I)

theorem EmbeddingDrop.project (v : EmbeddingDrop n φ I) :
    ∃ u : Sequence P U, φ = u.proj ∧ ProjectedDrop n u I := by
  obtain ⟨R,T,π,k,r,d,X,j,g,α,δ,hj,t,rfl,x,w⟩ := v
  obtain ⟨s,rfl,l⟩ := w.project
  exact ⟨(Sequence.chart j).comp s,rfl,R,T,π,k,r,d,X,j,s,α,δ,hj,t,rfl,x,l⟩

namespace ProjectedDrop

theorem forget (v : ProjectedDrop n u₀ I) : EmbeddingDrop n u₀.proj I := by
  obtain ⟨R,T,π,k,r,d,X,j,g,α,δ,hj,t,rfl,x,w⟩ := v
  exact ⟨R,T,π,k,r,d,X,j,g.proj,α,δ,hj,t,rfl,x,w.forget⟩

theorem control (v : ProjectedDrop n u₀ I) :
    Retains u₀.route I ∧ Within u₀.route (large P n) := by
  obtain ⟨_,_,_,_,_,_,_,j,_,_,_,hj,t,rfl,_,w⟩ := v
  exact ⟨⟨t,w.control.2.1⟩,trivial,w.control.2.2.mono (large_preimage j n).ge⟩

theorem compare (v : ProjectedDrop n u₀ I) (u : ProjectedDrop n v₀ J₀)
    (f : z.FitsIn I J₀) : Stagewise z u₀.route v₀.route := by
  obtain ⟨_,_,_,_,_,_,_,j,_,_,_,hj,a,rfl,x,w⟩ := v
  obtain ⟨_,_,_,_,_,_,_,i,_,_,_,hi,b,rfl,y,t⟩ := u
  obtain ⟨e⟩ := SharedOpen.charts f a b
  exact (Stagewise.charts z j i).comp e (x.projected y w t (e.fits f))

theorem higher (v : ProjectedDrop n u₀ I) (l : LocalBound Q J₀ n)
    (t : z.FitsIn I J₀) : Event.view z.left (events u₀.route) = [] := by
  apply v.control.2.empty_view
  rw [large_preimage,← large_preimage z.right]
  exact Set.eq_empty_of_forall_notMem fun y h => h.2 (l _ ⟨t.2 ⟨y,rfl⟩,h.1⟩)

end ProjectedDrop

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
