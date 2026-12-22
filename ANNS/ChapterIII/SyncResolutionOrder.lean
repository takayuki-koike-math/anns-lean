module

public import ANNS.ChapterIII.SyncOrderedFiniteness

/-! # ANNS III.2.71–72. The desingularization by a single ordered family of blowups -/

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
variable {A₀ B₀ C₀ : LowerSet ℚ} {U₀ : Opens R.space} {t₀ : ℚ}
variable {s₀ : OrderedBlowups π Z}

namespace ResolutionAtlas

variable (a : ResolutionAtlas π) (D : CompactExhaustion R.space)

/-- The data are independent of the choices of presentation made when
restricting to a particular test open. -/
def order : OrderedBlowups π (singular R) where
  level := AtCut.level D a
  first := AtCut.first D a
  last := AtCut.last D a
  proper C := (AtCut.valid D a C).centers.modification
  map {_ _} h := (AtCut.valid D a _).arrow (AtCut.valid D a _) h
  comm h := AtCut.comm h
  center t := Windows.center D a t (AtCut.level D a (LowerSet.Iio t))
  stage _ := AtCut.adjacent (AtCut.valid D a _) (AtCut.valid D a _)
  support := Windows.locus D a
  projects _ := Windows.image_center D a (AtCut.valid D a _)
  inside := Windows.singular_locus D a
  locallyFinite := Windows.locally_finite D a
  finite _ := Windows.finite_labels D a
  idle h := by
    intro G J i hi q e d
    exact (AtCut.valid D a _).idle (AtCut.valid D a _) h e d

theorem covers : (⋃ t, (a.order D).support t) = singular R :=
  Windows.union_eq D a

end ResolutionAtlas

/-- The countable linear order of stages is global. In each relatively
compact open of the original target only finitely many of the stage
morphisms are nontrivial. -/
theorem ordered_blowups (h : IsComplexSpace R) (hr : Reduced R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Desingularization π ∧
      LogModification (singularIdeal R) π ∧
      ∃ s : OrderedBlowups π (singular R),
        (⋃ t, s.support t) = singular R ∧
        (∀ U : Opens R.space, IsCompact (closure (U : Set R.space)) → (s.changes U).Finite) ∧
        (IsCompact (singular R) → {t | (s.center t).Nonempty}.Finite) := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := remark_2_30 h
  let D := CompactExhaustion.choice R.space
  obtain ⟨T,π,b,⟨a⟩⟩ := ordered_resolution h hr
  refine ⟨T,π,b,a.log,a.order D,a.covers D,(a.order D).finite_changes,?_⟩
  intro c
  rw [← (a.order D).active_univ]
  exact (a.order D).active_global c

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
