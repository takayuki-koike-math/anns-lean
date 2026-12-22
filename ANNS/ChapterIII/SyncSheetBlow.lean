module

public import ANNS.ChapterIII.SyncSheetPresentation

/-! # ANNS III.2.71–72. Paired and one-sided blowups of abstract spaces -/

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

/-- An ambient blowup and its effect on the abstract space. -/
structure SheetBlow (b : Stage π Z) (φ : U ⟶ P) (α : SheetPresentation n R P)
    (α₁ : SheetPresentation n T U) (F : Set P.space) : Prop where
  path : ProperPath (.blow b) α.ideal α₁.ideal
  center : α.Center Z F
  stage : Stage φ F
  motion : Nonempty (SheetMove π φ α.proj α₁.proj)
  dense : Dense ((α₁.proj ≫ φ).val.base ⁻¹' Fᶜ)

variable {b₀ : Stage π Z} {c₀ : Stage ρ W}

theorem SheetBlow.both (v : SheetBlow b₀ φ α α₁ F) (u : SheetBlow c₀ ψ β β₁ H)
    (p : a.Generated) (l : a.Keeps α.ideal β.ideal)
    (t : SheetLink a α.proj β.proj z) (f : a.Fixed Z W) :
    ∃ e : z.Above φ ψ, SheetLink (a.carry π ρ) α₁.proj β₁.proj e.upper := by
  have r := Together.blow b₀ c₀ f
  have k : (a.carry π ρ).Keeps α₁.ideal β₁.ideal := r.proper p α.size β.size l v.path u.path
  obtain ⟨e⟩ := SharedOpen.blow v.stage u.stage (v.center.compare u.center t f)
  refine ⟨e,t.lift v.motion.some u.motion.some e v.stage.over v.dense α₁.size.manifold k ?_⟩
  intro w h
  obtain ⟨d⟩ := SharedOpen.blow (w := w) b₀ c₀ (f h)
  exact ⟨d,d.carry h⟩

theorem SheetBlow.alone (v : SheetBlow b₀ φ α α₁ F)
    (p : a.Generated) (l : a.Keeps α.ideal β.ideal)
    (t : SheetLink a α.proj β.proj z) (f : a.Fixed Z ∅) :
    ∃ e : z.Above φ (𝟙 Q), SheetLink (a.left π) α₁.proj β.proj e.upper := by
  have d : Detached a (.blow b₀) := f
  have k : (a.left π).Keeps α₁.ideal β.ideal := d.proper p α.size β.size l v.path
  obtain ⟨e⟩ := SharedOpen.away v.stage (v.center.miss t f)
  refine ⟨e,t.lift v.motion.some (SheetMove.stay β.proj) e v.stage.over v.dense
    α₁.size.manifold k ?_⟩
  intro w h
  obtain ⟨d⟩ := SharedOpen.away (w := w) b₀ (f h)
  exact ⟨d,d.carry_left h⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
