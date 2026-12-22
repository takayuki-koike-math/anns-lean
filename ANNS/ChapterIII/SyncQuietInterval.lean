module

public import ANNS.ChapterIII.SyncLinkCenters

/-! # ANNS III.2.71–72. Isomorphisms on regions with no intervening centers -/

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

namespace Windows

variable (D : CompactExhaustion R.space) (a : ResolutionAtlas π)

theorem interval_empty (h : range i.val.base ⊆ range (incl D n).val.base)
    (e : ∀ t : ℚ, t ∉ B₀ → t ∈ C₀ → i.val.base ⁻¹' locus D a t = ∅) :
    Event.view i (interval D a B₀ C₀ n) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b v
  obtain ⟨s,x,hx⟩ := Event.mem_view.mp v
  obtain ⟨⟨t,c⟩,l,rfl⟩ := List.mem_map.mp s
  obtain ⟨d,f,g⟩ := Labels.during_mem.mp l
  have w : x ∈ i.val.base ⁻¹' locus D a t := (at_label D a d (h ⟨x,rfl⟩)).mpr hx
  rw [e _ f g] at w
  exact notMem_empty _ w

end Windows

namespace AtCut

theorem quiet (x : AtCut D₀ atlas B₀ u) (y : AtCut D₀ atlas C₀ v)
    (l : B₀ ≤ C₀) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : range i.val.base ⊆ range (Windows.incl D₀ n).val.base)
    (e : ∀ t : ℚ, t ∉ B₀ → t ∈ C₀ → i.val.base ⁻¹' Windows.locus D₀ atlas t = ∅) :
    Coincide i u.proj v.proj := by
  have s := (Windows.between D₀ atlas l n).unchanged (h.trans (Windows.small D₀ n))
    (Windows.interval_empty D₀ atlas h e)
  exact ((x.restrict h).trans s).trans (y.restrict h).symm

theorem quiet_square (x : AtCut D₀ atlas B₀ u) (y : AtCut D₀ atlas C₀ v)
    (l : B₀ ≤ C₀) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : range i.val.base ⊆ range (Windows.incl D₀ n).val.base)
    (e : ∀ t : ℚ, t ∉ B₀ → t ∈ C₀ → i.val.base ⁻¹' Windows.locus D₀ atlas t = ∅)
    (d : Square i q₀ u.proj) :
    Nonempty (Square d.lift (𝟙 _) (x.arrow y l)) := by
  have f : Nonempty (Square i (𝟙 J ≫ q₀) v.proj) := by
    rw [Category.id_comp]
    exact (x.quiet y l h e).exchange d
  exact ⟨(x.full_square y l d f.some).choose⟩

theorem iso (x : AtCut D₀ atlas B₀ u) (y : AtCut D₀ atlas C₀ v)
    (l : B₀ ≤ C₀) {U : Opens R.space} (k : IsCompact (closure (U : Set R.space)))
    (e : ∀ t : ℚ, t ∉ B₀ → t ∈ C₀ → Disjoint (U : Set R.space) (Windows.locus D₀ atlas t)) :
    IsoOver (x.arrow y l) (preOpen u.proj U) := by
  obtain ⟨n,g⟩ := Windows.cover D₀ k
  let i := inclusion R U
  have b : range i.val.base = (U : Set R.space) := OpenLift.incl_range _ _
  obtain ⟨J,q,⟨d⟩⟩ := inverse_image i u.proj
  have m : ∀ t : ℚ, t ∉ B₀ → t ∈ C₀ → i.val.base ⁻¹' Windows.locus D₀ atlas t = ∅ :=
    fun t r s => Set.eq_empty_of_forall_notMem fun z hz =>
      Set.disjoint_left.mp (e t r s) (b.le ⟨z,rfl⟩) hz
  obtain ⟨w⟩ := x.quiet_square y l (b.le.trans (subset_closure.trans g)) m d
  apply iso_region w
  rw [d.full,b]
  exact Subset.rfl

end AtCut

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
