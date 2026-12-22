module

public import ANNS.ChapterIII.SyncStageDescent

/-! # ANNS III.2.71–72. The image of a center in another presentation of the same projection -/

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

namespace Presentation

variable {p : N ⟶ P} {j₀ : P ⟶ R} {A : Set L.space}

/-- Move the center from a local presentation to the corresponding
open of the fixed intermediate space. -/
def image (s : Square i q₀ π) (t : Square i q₀ σ) (A : Set L.space) : Set T.space :=
  s.lift.val.base '' (t.lift.val.base ⁻¹' A)

theorem inside (s : Square i q₀ π) (t : Square i q₀ σ) (A : Set L.space) :
    image s t A ⊆ π.val.base ⁻¹' range i.val.base :=
  fun _ ⟨y,_,e⟩ => s.full.le ⟨y,e⟩

theorem projects (s : Square i q₀ π) (t : Square i q₀ σ) (A : Set L.space) :
    π.val.base '' image s t A = range i.val.base ∩ σ.val.base '' A := by
  ext x
  constructor
  · rintro ⟨_,⟨z,b,rfl⟩,rfl⟩
    exact ⟨⟨_,(s.point _).symm⟩,_,b,(t.point _).trans (s.point _).symm⟩
  rintro ⟨g,y,b,rfl⟩
  obtain ⟨z,rfl⟩ := t.above g
  exact ⟨_,⟨z,b,rfl⟩,(s.point z).trans (t.point z).symm⟩

/-- Two identifications over nested base opens commute. It suffices
to invoke uniqueness on the one fixed global projection. -/
theorem change (a : Over π Z)
    (s : Square i q₀ π) (t : Square i q₀ σ)
    (d : Square j₀ p π) (e : Square j₀ p σ)
    (h : range i.val.base ⊆ range j₀.val.base) :
    ∃ f : J ⟶ N, f ≫ d.lift = s.lift ∧ f ≫ e.lift = t.lift := by
  obtain ⟨f,hf,g⟩ := sub_open t.lift e.lift (by rw [t.full,e.full]; exact preimage_mono h)
  refine ⟨f,?_,g⟩
  have l : Dense ((s.lift ≫ π).val.base ⁻¹' Zᶜ) :=
    a.dense.preimage (embedding s.lift).isOpenMap
  apply unique_over a (space_out s.lift a.source)
    (ReducedFunctions.reduced_open s.lift a.sourceReduced) l _ rfl
  rw [Category.assoc,d.comm,← e.comm,← Category.assoc,g,t.comm,s.comm]

theorem pull (a : Over π Z)
    (s : Square i q₀ π) (t : Square i q₀ σ)
    (d : Square j₀ p π) (e : Square j₀ p σ)
    (h : range i.val.base ⊆ range j₀.val.base) (A : Set L.space) :
    s.lift.val.base ⁻¹' image d e A = t.lift.val.base ⁻¹' A := by
  obtain ⟨f,g,b⟩ := change a s t d e h
  ext z
  rw [mem_preimage,mem_preimage,← map_comp _ _ g,← map_comp _ _ b]
  exact (embedding d.lift).injective.mem_set_image

end Presentation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
