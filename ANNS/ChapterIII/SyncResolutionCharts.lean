module

public import ANNS.ChapterIII.SyncResolutionCompare

/-! # ANNS III.2.71–72. Exact restrictions of chosen resolution histories on every compact interior -/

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
attribute [local instance] LocalBlowups.Chart.opened
variable {T₀ : Compacts R.space → LocRingSpC} {p₀ : ∀ c, Sequence R (T₀ c)}
    {M₁ : Compacts R.space → LocalBlowups.Chart (singular R)}

theorem resolution_family {ι : Type} (P : ι → LocRingSpC) (I : ∀ i, Set (P i).space)
    (h : ∀ i, IsComplexSpace (P i)) (hr : ∀ i, Reduced (P i)) (c : ∀ i, IsCompact (I i)) :
    ∃ (U : ι → LocRingSpC) (t : ∀ i, Sequence (P i) (U i)),
      (∀ i, ResolutionRun (t i) (I i)) ∧
      (∀ i, IsComplexManifold (U i) ∧ Principalized (singularIdeal (P i)) (t i).proj ∧
        Retains (t i).route (I i) ∧ Within (t i).route (singular (P i))) ∧
      ∀ i j (z : SharedOpen (P i) (P j)), z.FitsIn (I i) (I j) →
        Nonempty (z.Above (t i).proj (t j).proj) ∧ Stagewise z (t i).route (t j).route := by
  choose U t v using fun i => ResolutionRun.build (h i) (hr i) (c i)
  exact ⟨U,t,v,fun i => ⟨(v i).smooth,(v i).principal,(v i).control (h i)⟩,
    fun i j _ => (v i).compare (v j)⟩

theorem resolution_charts (h : IsComplexSpace R) (hr : Reduced R)
    (v : ∀ c : Compacts R.space, ResolutionRun (p₀ c) c) :
    ∃ M : Compacts R.space → LocalBlowups.Chart (singular R),
      CompactCharts (fun c => (p₀ c).proj) M ∧
      ∀ c, LogResolution (singularIdeal (M c).base) (M c).proj := by
  obtain ⟨M,a,b⟩ := CompactCharts.build (f₀ := fun i => (p₀ i).proj) h hr
    (SingularLocus.analytic h) (dense_outside h hr)
    (fun i => ⟨_,(p₀ i).route,(v i).control h⟩)
    (fun i j _ u => ((v i).compare (v j) u).1)
  refine ⟨M,a,?_⟩
  intro i
  obtain ⟨d⟩ := a.square i
  have s := b i
  have p := (M i).proper
  have z : (M i).incl.val.base ⁻¹' singular R = (singularIdeal (M i).base).support :=
    (SingularLocus.preimage_open (M i).incl).trans (singular_support p.target).symm
  rw [z] at s p
  have g := pull_principal d (v i).principal
  rw [singular_ideal_pull] at g
  exact ⟨manifold d.lift (v i).smooth,s,p,g⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
