module

public import ANNS.ChapterIII.SyncLocalCoincidence

/-! # ANNS III.2.71–72. Local recognition of a global blowup with a prescribed center -/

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
variable {xs ys : List (ℚ × Event R)} {a₀ b₀ : Event R} {d₀ : ℚ}
    {D₀ : CompactExhaustion R.space} {atlas : ResolutionAtlas π}
variable {as₀ bs₀ cs₀ : List (Event R)}
variable {u v w₀ : Vertex R}
variable {σ : L ⟶ R} {ψ₀ : S ⟶ R} {q₀ : J ⟶ G}
variable {A₀ B₀ C₀ : LowerSet ℚ}
attribute [local instance] LocalBlowups.Chart.opened
variable {τ₀ : L ⟶ T} {p₁ : N ⟶ J}
    {x : AtCut D₀ atlas B₀ u} {y : AtCut D₀ atlas C₀ v}

open Branches

/-- The complete restriction around every point is a blowup at the
restriction of the proposed center. -/
def StageNear (π : T ⟶ R) (Z : Set R.space) : Prop :=
  ∀ x : R.space, ∃ (G : LocRingSpC) (i : G ⟶ R) (J : LocRingSpC) (q : J ⟶ G),
    LocallyRingedSpace.IsOpenImmersion i.val ∧ x ∈ range i.val.base ∧
      Nonempty (Square i q π) ∧ Stage q (i.val.base ⁻¹' Z)

namespace StageNear

theorem smooth (a : StageNear π Z) : Resolution.Smooth R Z := by
  constructor
  · apply analytic_all.mpr
    intro x
    obtain ⟨G,i,J,q,hi,⟨y,rfl⟩,_,b⟩ := a x
    exact SingularLocus.open_test i (analytic_all.mp b.smooth.1 y)
  · intro x hx
    obtain ⟨G,i,J,q,hi,⟨y,rfl⟩,_,b⟩ := a x
    obtain ⟨n,g⟩ := b.smooth.2 y hx
    exact ⟨n,(SmoothLocus.open_iff i Z).mpr g⟩

theorem compare (a : StageNear π Z) (b : Stage σ Z) : EqualNear π σ := by
  intro x
  obtain ⟨G,i,J,q,hi,u,⟨d⟩,s⟩ := a x
  have g : BlowsUp (extendIdeal i (vanishing R Z)) q := by
    rw [IdentityGluing.vanishing_pull]
    exact RegularCenter.universal s
  obtain ⟨e⟩ := RegularCenter.comparison (RegularCenter.universal b) i g
  exact ⟨G,i,hi,u,Coincide.of_pair d e⟩

theorem global (a : StageNear π Z) (m : Over π K) (h : Z ⊆ K) : Stage π Z := by
  have v := m.dense.mono (preimage_mono (compl_subset_compl.mpr h))
  obtain ⟨S,σ,b,g,_⟩ := StrictBlowup.Gluing.stage m.target m.targetReduced a.smooth
    (m.downstairs.mono (compl_subset_compl.mpr h))
  obtain ⟨e,l,_⟩ := (a.compare b).iso m g v ((Route.blow b).preimage_dense m.downstairs)
  exact stage_of_iso b e l

end StageNear

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
