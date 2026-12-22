module

public import ANNS.ChapterIII.SyncIndexSupport

/-! # ANNS III.2.71–72. All intermediate spaces of a finite history -/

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

/-- A space at a specified position of the history, with its map to the
original base. -/
structure Vertex (R : LocRingSpC) where
  obj : LocRingSpC
  proj : obj ⟶ R

def Vertex.start (R : LocRingSpC) : Vertex R := ⟨R,𝟙 R⟩

def Vertex.under (i : R ⟶ P) (x : Vertex R) : Vertex P := ⟨x.obj,x.proj ≫ i⟩

def Event.before (a : Event R) : Vertex R := ⟨a.base,a.proj⟩
def Event.after (a : Event R) : Vertex R := ⟨a.top,a.blow ≫ a.proj⟩

theorem Event.before_under (i : R ⟶ P) (a : Event R) :
    (Event.under i a).before = a.before.under i := rfl

theorem Event.after_under (i : R ⟶ P) (a : Event R) :
    (Event.under i a).after = a.after.under i := by
  simp [Event.under,Event.after,Vertex.under]

/-- A chart change which contains the full inverse image of K. -/
def Jump (K : Set R.space) (x y : Vertex R) : Prop :=
  ∃ j : y.obj ⟶ x.obj, LocallyRingedSpace.IsOpenImmersion j.val ∧
    j ≫ x.proj = y.proj ∧ x.proj.val.base ⁻¹' K ⊆ range j.val.base

/-- In chronological order, a history is a list of actual centers,
interspersed with chart changes that omit no part above K. -/
inductive Passage (K Z : Set R.space) :
    Vertex R → Vertex R → List (Event R) → Prop
  | done {x y} (j : Jump K x y) : Passage K Z x y []
  | more {x y} {a : Event R} {l} (j : Jump K x a.before) (h : a.support ⊆ Z)
      (t : Passage K Z a.after y l) : Passage K Z x y (a::l)

variable {u v w₀ : Vertex R}

namespace Jump

theorem refl (K : Set R.space) (u : Vertex R) : Jump K u u :=
  ⟨𝟙 _,iso_open (Iso.refl _),Category.id_comp _,fun y _ => ⟨y,rfl⟩⟩

theorem trans (a : Jump K u v) (b : Jump K v w₀) : Jump K u w₀ := by
  obtain ⟨i,hi,e,f⟩ := a
  obtain ⟨j,hj,l,g⟩ := b
  refine ⟨j ≫ i,comp_open _ _,by rw [Category.assoc,e,l],?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := f hx
  have t : v.proj.val.base y ∈ K := by
    rw [← map_comp _ _ e]
    exact hx
  obtain ⟨z,rfl⟩ := g t
  exact ⟨z,rfl⟩

theorem under (i : R ⟶ P) (a : Jump (i.val.base ⁻¹' F) u v) :
    Jump F (u.under i) (v.under i) := by
  obtain ⟨j,hj,e,f⟩ := a
  exact ⟨j,hj,by change j ≫ u.proj ≫ i = v.proj ≫ i; rw [← Category.assoc,e],f⟩

end Jump

namespace Passage

theorem refl (K Z : Set R.space) (u : Vertex R) : Passage K Z u u [] :=
  .done (.refl _ _)

theorem prepend (a : Jump K u v) (b : Passage K Z v w₀ as₀) :
    Passage K Z u w₀ as₀ := by
  cases b with
  | done j => exact .done (a.trans j)
  | more j h t => exact .more (a.trans j) h t

theorem append (a : Passage K Z u v as₀) (b : Passage K Z v w₀ bs₀) :
    Passage K Z u w₀ (as₀ ++ bs₀) := by
  induction a with
  | done j => exact b.prepend j
  | more j h _ ih => exact .more j h (ih b)

theorem under (i : R ⟶ P) {I : Set P.space}
    (a : Passage (i.val.base ⁻¹' F) (i.val.base ⁻¹' I) u v as₀) :
    Passage F I (u.under i) (v.under i) (as₀.map (Event.under i)) := by
  induction a with
  | done j => exact .done (j.under i)
  | @more x y a l j h _ ih =>
    refine .more (j.under i) ?_ ?_
    · rw [Event.under_support]
      exact image_subset_iff.mpr h
    · rw [Event.after_under]; exact ih

end Passage

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
