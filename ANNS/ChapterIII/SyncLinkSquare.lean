module

public import ANNS.ChapterIII.SyncLinkLocal

/-! # ANNS III.2.71–72. Cancellation of a common lower projection in full squares -/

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

/-- If the outer rectangle and the lower square are full inverse
images, then the upper square is a full inverse image as well. The
commuting relation follows from uniqueness on the reduced source. -/
theorem relative_square (a : Over π Z) (b : Over σ Z)
    (e : τ₀ ≫ π = σ) (d : Square i q₀ π) (t : Square i (p₁ ≫ q₀) σ) :
    ∃ c : Square d.lift p₁ τ₀, c.lift = t.lift := by
  have w : t.lift ≫ τ₀ = p₁ ≫ d.lift := by
    have f : Dense ((t.lift ≫ σ).val.base ⁻¹' Zᶜ) :=
      b.dense.preimage (embedding t.lift).isOpenMap
    apply unique_over a (space_out t.lift b.source)
      (ReducedFunctions.reduced_open t.lift b.sourceReduced) f
    · rw [Category.assoc,e]
    · rw [Category.assoc,d.comm,t.comm,Category.assoc]
  refine ⟨⟨t.lift,t.immersion,w,?_⟩,rfl⟩
  rw [t.full,d.full,← preimage_comp]
  ext x
  rw [mem_preimage,mem_preimage,Function.comp_apply,map_comp _ _ e]

namespace AtCut

variable {z₀ : AtCut D₀ atlas A₀ w₀}

/-- The unique transition over the original space. -/
def arrow (x : AtCut D₀ atlas B₀ u) (y : AtCut D₀ atlas C₀ v) (h : B₀ ≤ C₀) :
    v.obj ⟶ u.obj := (x.lift y h).choose

theorem comm (h : B₀ ≤ C₀) : x.arrow y h ≫ u.proj = v.proj := (x.lift y h).choose_spec.1

theorem unique (h : B₀ ≤ C₀) {f : v.obj ⟶ u.obj} (e : f ≫ u.proj = v.proj) :
    f = x.arrow y h := (x.lift y h).choose_spec.2 _ e

theorem identity (x : AtCut D₀ atlas B₀ u) : x.arrow x le_rfl = 𝟙 u.obj :=
  (unique le_rfl (Category.id_comp _)).symm

theorem compose (z : AtCut D₀ atlas A₀ w₀) (x : AtCut D₀ atlas B₀ u)
    (y : AtCut D₀ atlas C₀ v) (e : A₀ ≤ B₀) (h : B₀ ≤ C₀) :
    x.arrow y h ≫ z.arrow x e = z.arrow y (e.trans h) := by
  apply unique
  rw [Category.assoc,comm,comm]

theorem full_square (x : AtCut D₀ atlas B₀ u) (y : AtCut D₀ atlas C₀ v) (h : B₀ ≤ C₀)
    (d : Square i q₀ u.proj) (t : Square i (p₁ ≫ q₀) v.proj) :
    ∃ c : Square d.lift p₁ (x.arrow y h), c.lift = t.lift :=
  relative_square x.centers.modification y.centers.modification (comm h) d t

end AtCut

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
