module

public import ANNS.ChapterIII.SyncCutVertices

/-! # ANNS III.2.71–72. Compatibility of every intermediate projection on overlaps -/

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

theorem Event.selected_late (i : G ⟶ R) (C : LowerSet ℚ) (xs : List (ℚ × Event R)) :
    view i ((Labels.late C xs).map Prod.snd) =
      (Labels.late C (selected i xs)).map Prod.snd := by
  rw [← map_selected]
  unfold selected Labels.keep Labels.late
  rw [List.filter_comm]

namespace Windows

variable (D : CompactExhaustion R.space) (a : ResolutionAtlas π)
    [LocallyRingedSpace.IsOpenImmersion i.val]

theorem final_projection (h : range i.val.base ⊆ range (incl D n).val.base) :
    Coincide i π (finish D a n).proj :=
  a.full (compact D n) _ i (h.trans (small D n))

theorem common_future (C : LowerSet ℚ)
    (h : range i.val.base ⊆ range (incl D n).val.base)
    (g : range i.val.base ⊆ range (incl D m).val.base) :
    List.Forall₂ (Event.Agrees (SharedOpen.diagonal i))
      (Event.view i (future D a C n)) (Event.view i (future D a C m)) := by
  rw [future,future,Event.selected_late,Event.selected_late]
  exact Labels.compare_late (common D a h g) C

theorem compare_vertex (C : LowerSet ℚ)
    (h : range i.val.base ⊆ range (incl D n).val.base)
    (g : range i.val.base ⊆ range (incl D m).val.base) :
    Coincide i (vertex D a C n).proj (vertex D a C m).proj := by
  have t := (final_projection D a h).symm.trans (final_projection D a g)
  exact (rest D a C n).compare (rest D a C m) (h.trans (small D n)) (g.trans (small D m))
    t (common_future D a C h g)

theorem initial_projection (h : range i.val.base ⊆ range (incl D n).val.base) :
    Coincide i (𝟙 R) (vertex D a ⊥ n).proj := by
  have e : past D a ⊥ n = [] := by rw [past,Labels.early_bot,List.map_nil]
  exact (beginning D a ⊥ n).unchanged (h.trans (small D n)) (by rw [e]; rfl)

theorem last_projection (h : range i.val.base ⊆ range (incl D n).val.base) :
    Coincide i π (vertex D a ⊤ n).proj := by
  rw [top]
  exact final_projection D a h

end Windows

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
