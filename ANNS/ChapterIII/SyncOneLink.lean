module

public import ANNS.ChapterIII.SyncGlobalCenter

/-! # ANNS III.2.71–72. One global blowup at each rational label -/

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

variable (x : AtCut D₀ atlas (LowerSet.Iio t₀) u)
    (y : AtCut D₀ atlas (LowerSet.Iic t₀) v)
    {η₀ : J ⟶ R.restrict (Windows.region D₀ n)}

/-- If the local history has this occurrence, use its actual stage,
including the entire inverse image of its center. -/
theorem at_occurrence (h : (t₀,a₀) ∈ Windows.list D₀ atlas n)
    (d : Square (Windows.incl D₀ n) η₀ u.proj) :
    ∃ (N : LocRingSpC) (p : N ⟶ J),
      Nonempty (Square d.lift p (x.arrow y (Labels.adjacent t₀))) ∧
      Stage p (d.lift.val.base ⁻¹' Windows.center D₀ atlas t₀ u) := by
  obtain ⟨e⟩ := (x.before h).exchange d
  obtain ⟨N,p,⟨s⟩⟩ := inverse_image e.lift a₀.blow
  obtain ⟨b⟩ := (y.after h).symm.exchange (e.compose s)
  refine ⟨N,p,⟨(x.full_square y (Labels.adjacent t₀) d b).choose⟩,?_⟩
  rw [Windows.center_pull D₀ atlas x h d e]
  exact stage_pull s a₀.stage

theorem no_occurrence (h : ¬ ∃ b, (t₀,b) ∈ Windows.list D₀ atlas n)
    (d : Square (Windows.incl D₀ n) η₀ u.proj) :
    Nonempty (Square d.lift (𝟙 _) (x.arrow y (Labels.adjacent t₀))) ∧
      Stage (𝟙 J) (d.lift.val.base ⁻¹' Windows.center D₀ atlas t₀ u) := by
  constructor
  · apply x.quiet_square y (Labels.adjacent t₀) (n := n) Subset.rfl _ d
    intro s f g
    rw [Labels.only f g]
    exact Windows.misses D₀ atlas h
  · rw [Windows.center_absent D₀ atlas x h d]
    have m := x.centers.modification
    exact stage_empty (space_out d.lift m.source) (ReducedFunctions.reduced_open d.lift m.sourceReduced)

theorem adjacent_near :
    StageNear (x.arrow y (Labels.adjacent t₀)) (Windows.center D₀ atlas t₀ u) := by
  intro z
  obtain ⟨n,h⟩ := Windows.point D₀ (u.proj.val.base z)
  obtain ⟨J,q,⟨d⟩⟩ := inverse_image (Windows.incl D₀ n) u.proj
  by_cases g : ∃ b, (t₀,b) ∈ Windows.list D₀ atlas n
  · obtain ⟨b,l⟩ := g
    obtain ⟨N,p,t,s⟩ := x.at_occurrence y l d
    exact ⟨J,d.lift,N,p,d.immersion,d.above h,t,s⟩
  · exact ⟨J,d.lift,J,𝟙 _,d.immersion,d.above h,x.no_occurrence y g d⟩

/-- The arrow at a label is the blowup of a smooth closed center in
the global space immediately preceding it. -/
theorem adjacent :
    Stage (x.arrow y (Labels.adjacent t₀)) (Windows.center D₀ atlas t₀ u) :=
  (x.adjacent_near y).global (x.modification y _) (Windows.center_subset D₀ atlas x)

end AtCut

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
