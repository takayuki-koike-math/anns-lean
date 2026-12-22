module

public import ANNS.ChapterIII.SyncResolutionWindows

/-! # ANNS III.2.71–72. The same rational labels on every common open -/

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

namespace Windows

variable (D : CompactExhaustion R.space) (a : ResolutionAtlas π)

def list (n : ℕ) := (dates D a n).list

theorem ordered (n : ℕ) : Labels.Ordered (list D a n) := (dates D a n).ordered

theorem forget (n : ℕ) : (list D a n).map Prod.snd = events (path D a n).route :=
  (dates D a n).forget

theorem supported (n : ℕ) (h : (d₀,a₀) ∈ list D a n) : a₀.support ⊆ singular R := by
  have v := ((a.run (compact D n)).control a.log.modification.target).2
  apply v.support a₀
  rw [show events (a.seq (compact D n)).route = _ from (forget D a n).symm]
  exact List.mem_map.mpr ⟨_,h,rfl⟩

theorem times_mono (h : range i.val.base ⊆ range (incl D n).val.base) (l : n ≤ m) :
    (Event.selected i (list D a n)).map Prod.fst =
    (Event.selected i (list D a m)).map Prod.fst := by
  induction l with
  | refl => rfl
  | @step m hm ih =>
    exact ih.trans (Event.retained_times (h.trans (mono D hm)) (successor D a m))

theorem common [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : range i.val.base ⊆ range (incl D n).val.base)
    (v : range i.val.base ⊆ range (incl D m).val.base) :
    List.Forall₂ (Labels.Aligned (Event.Agrees (SharedOpen.diagonal i)))
      (Event.selected i (list D a n)) (Event.selected i (list D a m)) := by
  apply Event.match_on
  · rw [forget,forget]
    exact a.compatible _ _ _ (h.trans (small D n)) (v.trans (small D m))
  exact (times_mono D a h (le_max_left n m)).trans (times_mono D a v (le_max_right n m)).symm

theorem occurrence [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : range i.val.base ⊆ range (incl D n).val.base)
    (v : range i.val.base ⊆ range (incl D m).val.base)
    (s : (d₀,a₀) ∈ list D a n) (e : Event.visible i a₀) :
    ∃ b, (d₀,b) ∈ list D a m ∧ Event.visible i b ∧ Event.Agrees (SharedOpen.diagonal i) a₀ b := by
  obtain ⟨b,u,g⟩ := Labels.occurrence (common D a h v) (Event.mem_selected.mpr ⟨s,e⟩)
  exact ⟨b,(Event.mem_selected.mp u).1,(Event.mem_selected.mp u).2,g⟩

theorem agree [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : range i.val.base ⊆ range (incl D n).val.base)
    (v : range i.val.base ⊆ range (incl D m).val.base)
    (s : (d₀,a₀) ∈ list D a n) (u : (d₀,b₀) ∈ list D a m) (e : Event.visible i a₀) :
    Event.Agrees (SharedOpen.diagonal i) a₀ b₀ := by
  obtain ⟨b,o,_,t⟩ := occurrence D a h v s e
  obtain rfl := (ordered D a m).unique o u
  exact t

end Windows

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
