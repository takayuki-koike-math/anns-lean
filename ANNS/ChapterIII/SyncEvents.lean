module

public import ANNS.ChapterIII.SyncFullResolution

/-! # ANNS III.2.71–72. Remembering the actual center and its preceding map at each stage -/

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

/-- A single center, before projection to the original space. -/
structure Event (R : LocRingSpC) where
  base : LocRingSpC
  top : LocRingSpC
  proj : base ⟶ R
  blow : top ⟶ base
  center : Set base.space
  stage : Stage blow center

namespace Event

variable (a : Event R)

def support : Set R.space := a.proj.val.base '' a.center

def visible (i : G ⟶ R) (a : Event R) : Prop :=
  (i.val.base ⁻¹' a.support).Nonempty

def under (i : R ⟶ P) (a : Event R) : Event P :=
  ⟨a.base,a.top,a.proj ≫ i,a.blow,a.center,a.stage⟩

def first (b : Stage π Z) : Event R := ⟨R,T,𝟙 _,π,Z,b⟩

theorem first_support (b : Stage π Z) : (first b).support = Z :=
  Set.image_id _

theorem under_support (π : R ⟶ P) (a : Event R) :
    (under π a).support = π.val.base '' a.support :=
  (Set.image_image π.val.base a.proj.val.base a.center).symm

theorem under_id : under (𝟙 R) a = a := by
  simp [under]

theorem under_comp (π : R ⟶ P) (ρ : P ⟶ U) :
    under ρ (under π a) = under (π ≫ ρ) a := by
  simp [under]

/-- A pair of full inverse images of the two intermediate spaces carrying
the very same center. -/
def Agrees (w : SharedOpen R S) (a : Event R) (b : Event S) : Prop :=
  ∃ d : w.Above a.proj b.proj,
    d.upper.left.val.base ⁻¹' a.center = d.upper.right.val.base ⁻¹' b.center

end Event

def events : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} → Route π k → List (Event R)
  | _,_,_,_,@Route.chart _ _ _ _ => []
  | _,_,_,_,@Route.blow _ _ _ _ b => [Event.first b]
  | _,_,_,_,@Route.comp _ _ _ π _ _ _ r t => events r ++ (events t).map (Event.under π)

theorem events_length (r : Route π k) : (events r).length = k := by
  induction r with
  | chart _ | blow _ => rfl
  | comp r t ih it => rw [events,List.length_append,List.length_map,ih,it]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
