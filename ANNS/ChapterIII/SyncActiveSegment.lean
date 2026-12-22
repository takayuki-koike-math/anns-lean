module

public import ANNS.ChapterIII.SyncExactChain

/-! # ANNS III.2.71–72. Removing a gap before the next nonempty center -/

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
variable {s₀ : OrderedBlowups π Z}
variable {p₀ : N ⟶ J} {l₀ : List ℚ} {f₀ : Finset ℚ}

namespace OrderedBlowups

/-- The list l realizes the interval from B to C on the whole
preimage of i, starting with any presentation of the earlier level. -/
def Segment (s : OrderedBlowups π Z) (i : G ⟶ R) (B C : LowerSet ℚ) (l : List ℚ) : Prop :=
  ∀ (J : LocRingSpC) (q : J ⟶ G), Square i q (s.level B).proj →
    ∃ (N : LocRingSpC) (p : N ⟶ J),
      Nonempty (Square i (p ≫ q) (s.level C).proj) ∧ s.ChainAt i q p l

variable [LocallyRingedSpace.IsOpenImmersion i.val]

theorem skip (s : OrderedBlowups π Z) (b : B₀ ≤ C₀)
    (g : ∀ t : ℚ, t ∉ B₀ → t ∈ C₀ → t ∉ s.active (range i.val.base))
    (d : Square i q₀ (s.level B₀).proj) :
    Nonempty (Square i q₀ (s.level C₀).proj) := by
  have v (t : ℚ) (h : t ∉ B₀) (e : t ∈ C₀) : Disjoint (range i.val.base) (s.support t) :=
    Set.disjoint_left.mpr fun x hx hy => g t h e ⟨x,hx,hy⟩
  obtain ⟨w⟩ := s.idle b v d
  have p := d.compose w
  rw [s.comm,Category.id_comp] at p
  exact ⟨p⟩

theorem empty_segment (s : OrderedBlowups π Z) (b : B₀ ≤ C₀)
    (g : ∀ t : ℚ, t ∉ B₀ → t ∈ C₀ → t ∉ s.active (range i.val.base)) :
    s.Segment i B₀ C₀ [] := by
  intro J q d
  have a := s.proper B₀
  exact ⟨J,𝟙 _,by rw [Category.id_comp]; exact s.skip b g d,
    .endIso (identity_over (space_out d.lift a.source) (ReducedFunctions.reduced_open d.lift a.sourceReduced))⟩

theorem cons_segment (s : OrderedBlowups π Z) (b : B₀ ≤ LowerSet.Iio t₀)
    (g : ∀ t : ℚ, t ∉ B₀ → t ∈ LowerSet.Iio t₀ → t ∉ s.active (range i.val.base))
    (a : t₀ ∈ s.active (range i.val.base)) (u : s.Segment i (LowerSet.Iic t₀) C₀ l₀) :
    s.Segment i B₀ C₀ (t₀ :: l₀) := by
  intro J q d
  obtain ⟨e⟩ := s.skip b g d
  obtain ⟨N,p,⟨f⟩⟩ := inverse_image e.lift (s.map (Labels.adjacent t₀))
  have k := e.compose f
  rw [s.comm] at k
  obtain ⟨P,z,t,l⟩ := u N _ k
  exact ⟨P,z ≫ p,by rw [Category.assoc]; exact t,.blow e f ((full_hit e).mpr a) l⟩

end OrderedBlowups

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
