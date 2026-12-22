module

public import ANNS.ChapterIII.SyncQuietOpen

/-! # ANNS III.2.71–72. A countable ordered family of actual global blowups -/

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

/-- A factorization of the single morphism π. Levels are indexed by
initial segments of the rationals, including both ends. The adjacent
maps are blowups at actual smooth closed centers. An interval with no
center above an open restricts to an isomorphism on its full inverse
image. This also rules out extra modifications at limit cuts. -/
structure OrderedBlowups (π : T ⟶ R) (Z : Set R.space) where
  level : LowerSet ℚ → Vertex R
  first : level ⊥ = Vertex.start R
  last : level ⊤ = ⟨T,π⟩
  proper : ∀ C, Over (level C).proj Z
  map : ∀ {B C : LowerSet ℚ}, B ≤ C → ((level C).obj ⟶ (level B).obj)
  comm : ∀ {B C : LowerSet ℚ} (h : B ≤ C), map h ≫ (level B).proj = (level C).proj
  center : ∀ t : ℚ, Set (level (LowerSet.Iio t)).obj.space
  stage : ∀ t, Stage (map (Labels.adjacent t)) (center t)
  support : ℚ → Set R.space
  projects : ∀ t, (level (LowerSet.Iio t)).proj.val.base '' center t = support t
  inside : ∀ t, support t ⊆ Z
  locallyFinite : LocallyFinite support
  finite : ∀ K : Set R.space, IsCompact K → {t | (K ∩ support t).Nonempty}.Finite
  idle : ∀ {B C : LowerSet ℚ} (h : B ≤ C) {G J : LocRingSpC} {i : G ⟶ R}
    [LocallyRingedSpace.IsOpenImmersion i.val] {q : J ⟶ G},
    (∀ t : ℚ, t ∉ B → t ∈ C → Disjoint (range i.val.base) (support t)) →
    ∀ d : Square i q (level B).proj, Nonempty (Square d.lift (𝟙 _) (map h))

namespace OrderedBlowups

variable (s : OrderedBlowups π Z)

theorem identity (C : LowerSet ℚ) : s.map (le_refl C) = 𝟙 _ := by
  have a := s.proper C
  exact unique_over a a.source a.sourceReduced a.dense (s.comm _) (Category.id_comp _)

theorem compose (h : A₀ ≤ B₀) (l : B₀ ≤ C₀) :
    s.map l ≫ s.map h = s.map (h.trans l) := by
  have a := s.proper C₀
  apply unique_over (s.proper A₀) a.source a.sourceReduced a.dense _ (s.comm _)
  rw [Category.assoc,s.comm,s.comm]

theorem modification (h : B₀ ≤ C₀) :
    Over (s.map h) ((s.level B₀).proj.val.base ⁻¹' Z) :=
  over_factor (s.proper B₀) (s.proper C₀) (s.comm h)

theorem center_over (t : ℚ) :
    s.center t ⊆ (s.level (LowerSet.Iio t)).proj.val.base ⁻¹' Z :=
  image_subset_iff.mp ((s.projects t).le.trans (s.inside t))

theorem closed (t : ℚ) : IsClosed (s.support t) := by
  rw [← s.projects]
  exact (s.proper _).proper.isClosedMap _ (analytic_closed (s.stage t).over.analytic)

theorem target (b : OrderedBlowups π Z) : Over π Z := by
  have v := b.proper ⊤
  rw [b.last] at v
  exact v

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
