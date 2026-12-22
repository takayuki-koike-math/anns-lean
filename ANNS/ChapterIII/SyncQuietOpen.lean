module

public import ANNS.ChapterIII.SyncCoincideLocal

/-! # ANNS III.2.71–72. Arbitrary open restrictions between cuts which see no changes -/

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
variable {p : N ⟶ P} {j₀ : P ⟶ R} {A₂ B₂ : Set T.space}
variable {t₀ : ℚ} {X₀ : AtCut D₀ atlas (LowerSet.Iio t₀) u} {Y₀ : AtCut D₀ atlas (LowerSet.Iic t₀) v}

namespace AtCut

theorem quiet_open (x : AtCut D₀ atlas B₀ u) (y : AtCut D₀ atlas C₀ v)
    (l : B₀ ≤ C₀) [LocallyRingedSpace.IsOpenImmersion i.val]
    (e : ∀ t : ℚ, t ∉ B₀ → t ∈ C₀ → Disjoint (range i.val.base) (Windows.locus D₀ atlas t)) :
    Coincide i u.proj v.proj := by
  apply Coincide.of_cover x.centers.modification y.centers.modification
  intro w
  obtain ⟨n,c⟩ := Windows.point D₀ (i.val.base w)
  let V : Opens G.space := ⟨i.val.base ⁻¹' range (Windows.incl D₀ n).val.base,
    (embedding (Windows.incl D₀ n)).isOpen_range.preimage i.val.base.hom.continuous⟩
  let j := inclusion G V
  have b : range j.val.base = (V : Set G.space) := OpenLift.incl_range _ _
  have g := comp_open j i
  refine ⟨_,j,inferInstance,g,b.ge c,x.quiet y l (n := n) ?_ ?_⟩
  · rintro _ ⟨z,rfl⟩
    exact b.le ⟨z,rfl⟩
  · exact fun t h f => Set.eq_empty_of_forall_notMem fun z hz =>
      Set.disjoint_left.mp (e t h f) ⟨j.val.base z,rfl⟩ hz

theorem idle (x : AtCut D₀ atlas B₀ u) (y : AtCut D₀ atlas C₀ v)
    (l : B₀ ≤ C₀) [LocallyRingedSpace.IsOpenImmersion i.val]
    (e : ∀ t : ℚ, t ∉ B₀ → t ∈ C₀ → Disjoint (range i.val.base) (Windows.locus D₀ atlas t))
    (d : Square i q₀ u.proj) :
    Nonempty (Square d.lift (𝟙 _) (x.arrow y l)) := by
  have f : Nonempty (Square i (𝟙 J ≫ q₀) v.proj) := by
    rw [Category.id_comp]
    exact (x.quiet_open y l e).exchange d
  exact ⟨(x.full_square y l d f.some).choose⟩

theorem iso_on_open (x : AtCut D₀ atlas B₀ u) (y : AtCut D₀ atlas C₀ v)
    (l : B₀ ≤ C₀) {U : Opens R.space}
    (e : ∀ t : ℚ, t ∉ B₀ → t ∈ C₀ → Disjoint (U : Set R.space) (Windows.locus D₀ atlas t)) :
    IsoOver (x.arrow y l) (preOpen u.proj U) := by
  let i := inclusion R U
  obtain ⟨J,q,⟨d⟩⟩ := inverse_image i u.proj
  have b : range i.val.base = (U : Set R.space) := OpenLift.incl_range _ _
  obtain ⟨w⟩ := x.idle y l (by rw [b]; exact e) d
  apply iso_region w
  rw [d.full,b]
  exact Subset.rfl

end AtCut

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
