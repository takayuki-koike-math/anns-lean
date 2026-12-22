module

public import ANNS.ChapterIII.SyncEvents

/-! # ANNS III.2.71–72. Correspondence before and after a blowup on an overlap -/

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
variable {σ : L ⟶ R} {q₁ : J ⟶ G} {D₁ : Set T.space} {E₁ : Set L.space}
variable {a₀ : Event R} {b₀ : Event S} {a₁ : Event T} {b₁ : Event L}
    {α : List (Event R)} {β : List (Event S)} {γ : List (Event T)} {δ : List (Event L)}

theorem image_on_square [LocallyRingedSpace.IsOpenImmersion i.val] (v : Square i q₁ π)
    (Y : Set T.space) :
    i.val.base ⁻¹' (π.val.base '' Y) = q₁.val.base '' (v.lift.val.base ⁻¹' Y) := by
  ext x
  constructor
  · rintro ⟨y,hy,e⟩
    obtain ⟨u,rfl⟩ := v.above (x := y) ⟨x,e.symm⟩
    exact ⟨u,hy,(embedding i).injective ((v.point _).symm.trans e)⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨v.lift.val.base y,hy,v.point y⟩

namespace Event

theorem visible_above (v : w.Above π ρ) :
    visible w.left (under π a₁) ↔ visible v.upper.left a₁ := by
  unfold visible
  rw [under_support,image_on_square v.first,image_nonempty]
  rfl

namespace Agrees

theorem support (h : Agrees w a₀ b₀) :
    w.left.val.base ⁻¹' a₀.support = w.right.val.base ⁻¹' b₀.support := by
  obtain ⟨d,z⟩ := h
  rw [Event.support,Event.support,image_on_square d.first,image_on_square d.second]
  exact congrArg (d.down.val.base '' ·) z

theorem flip (h : Agrees w a₀ b₀) : Agrees w.flip b₀ a₀ := by
  obtain ⟨d,z⟩ := h
  exact ⟨d.flip,z.symm⟩

theorem under (v : w.Above π ρ) (h : Agrees v.upper a₁ b₁) :
    Agrees w (Event.under π a₁) (Event.under ρ b₁) := by
  obtain ⟨d,z⟩ := h
  exact ⟨v.comp d,z⟩

theorem after (h : Agrees w a₀ b₀) :
    ∃ d : w.Above a₀.proj b₀.proj,
      d.upper.left.val.base ⁻¹' a₀.center = d.upper.right.val.base ⁻¹' b₀.center ∧
      Nonempty (d.upper.Above a₀.blow b₀.blow) := by
  obtain ⟨d,z⟩ := h
  exact ⟨d,z,SharedOpen.blow a₀.stage b₀.stage z⟩

end Agrees

end Event

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
