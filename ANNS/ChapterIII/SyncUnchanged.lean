module

public import ANNS.ChapterIII.SyncClosedLabels

/-! # ANNS III.2.71–72. Empty subhistories on a full inverse image -/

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

theorem within_iff_support : Within r Z ↔ ∀ a ∈ events r, a.support ⊆ Z := by
  refine ⟨Within.support,?_⟩
  induction r with
  | chart i => exact fun _ => trivial
  | blow b =>
    intro l
    have v := l (.first b) (List.mem_singleton_self _)
    rw [Event.first_support] at v
    exact v
  | @comp R T N π τ k d r t ih it =>
    intro l
    refine ⟨ih (fun a ha => l a (List.mem_append.mpr (.inl ha))),it (fun a ha => ?_)⟩
    have v := l (Event.under π a)
      (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,ha,rfl⟩)))
    rw [Event.under_support] at v
    exact image_subset_iff.mp v

theorem within_of_empty (h : Event.view i (events r) = []) :
    Within r (range i.val.base)ᶜ := by
  rw [within_iff_support]
  rintro b u _ hx ⟨y,rfl⟩
  have v : b ∈ Event.view i (events r) := Event.mem_view.mpr ⟨u,y,hx⟩
  rw [h] at v
  exact List.not_mem_nil v

theorem Retains.no_change (v : Retains r K) [LocallyRingedSpace.IsOpenImmersion i.val]
    (u : range i.val.base ⊆ K) (h : Event.view i (events r) = []) :
    Nonempty (Square i (𝟙 G) π) := by
  obtain ⟨e⟩ := (within_of_empty h).miss v (w := SharedOpen.diagonal i) u
    (Set.eq_empty_of_forall_notMem fun x l => l ⟨x,rfl⟩)
  exact SharedOpen.exchange (SharedOpen.unchanged i) e.flip

namespace Windows

variable (D : CompactExhaustion R.space) (a : ResolutionAtlas π)

theorem none_visible (f : range i.val.base ⊆ range (incl D n).val.base)
    (g : ∀ t, i.val.base ⁻¹' locus D a t = ∅) :
    Event.view i (events (path D a n).route) = [] := by
  rw [← forget,← Event.map_selected]
  have e : Event.selected i (list D a n) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨t,b⟩ l
    have v := (relevant D a f (d₀ := t)).mpr (List.mem_map.mpr ⟨_,l,rfl⟩)
    rw [g] at v
    exact Set.not_nonempty_empty v
  rw [e,List.map_nil]

theorem unchanged [LocallyRingedSpace.IsOpenImmersion i.val]
    (f : range i.val.base ⊆ range (incl D n).val.base)
    (g : ∀ t, i.val.base ⁻¹' locus D a t = ∅) :
    Nonempty (Square i (𝟙 G) π) := by
  have v := ((a.run (compact D n)).control a.log.modification.target).1
  have u := f.trans (small D n)
  obtain ⟨s⟩ := v.no_change u (none_visible D a f g)
  obtain ⟨e⟩ := a.full (compact D n) G i u
  exact SharedOpen.exchange s e.flip

end Windows

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
