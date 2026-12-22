module

public import ANNS.ChapterIII.SamuelNearCharts

/-! # ANNS III.2.71–72. Filling out the high stratum by shrinking the abstract target -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1070000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve SurfaceDescent OpenRestriction PointPrincipal
open Monomial Monomial.Separation Reduction Parallel
open MinimalAmbient
open scoped ENat
variable {A B : FiniteIdeal R} {D : FiniteIdeal T} {G : FiniteIdeal S}
variable {Γ : Comparisons R} {p₀ : A.carrierSpace ⟶ T}
variable {X Y : Set T.space} {K W : Set R.space} {M : Set S.space}
variable {i : S ⟶ R} {j : L ⟶ T} {c : T ⟶ R} {q : S ⟶ L} {l : L ⟶ R}
variable {α : S ⟶ R} {β : L ⟶ T} {O : LocRingSpC} {η : O ⟶ R}

theorem Cover.target_open (a : Cover Γ A n K p₀ X)
    [LocallyRingedSpace.IsOpenImmersion j.val] (w : X ⊆ range j.val.base)
    {q : A.carrierSpace ⟶ L} (e : q ≫ j = p₀) :
    Cover Γ A n K q (j.val.base ⁻¹' X) := by
  refine ⟨a.size,a.compact,a.generated,a.keeps,space_out j a.target,
    ReducedFunctions.reduced_open j a.reduced,sheets_target a.sheets e,
    synced_target a.synced e,compact_preimage_open j w a.subsetCompact,?_⟩
  rw [← large_preimage j]
  rintro y ⟨k,h⟩
  obtain ⟨x,hx,b⟩ := a.hits ⟨k,h⟩
  exact ⟨x,hx,(embedding j).injective ((map_comp _ _ e x).trans b)⟩

/-- Shrink the abstract target before descending a closed center from the
ambient comparison problem. This keeps both X and the full image of p. -/
theorem Cover.prepare (a : Cover Γ A n K p₀ X) :
    ∃ (L : LocRingSpC) (j : L ⟶ T) (q : A.carrierSpace ⟶ L),
      LocallyRingedSpace.IsOpenImmersion j.val ∧ X ⊆ range j.val.base ∧
      large L n ⊆ range q.val.base ∧ Cover Γ A n K q (j.val.base ⁻¹' X) := by
  let U : Opens T.space := ⟨range p₀.val.base ∪ (large T n)ᶜ,
    a.sheets.isOpenMap.isOpen_range.union (large_closed a.target a.reduced n).isOpen_compl⟩
  let j := inclusion T U
  have w : X ⊆ range j.val.base := by
    rw [OpenLift.incl_range]
    intro y hy
    by_cases b : y ∈ large T n
    · exact Or.inl (image_subset_range _ _ (a.hits ⟨hy,b⟩))
    exact Or.inr b
  have v : range p₀.val.base ⊆ range j.val.base :=
    subset_union_left.trans (OpenLift.incl_range T U).ge
  let q := OpenLift.factor j p₀ v
  have e : q ≫ j = p₀ := OpenLift.factor_comp j p₀ v
  refine ⟨_,j,q,inferInstance,w,?_,a.target_open w e⟩
  rw [← large_preimage j]
  intro y hy
  obtain ⟨x,hx⟩ := show j.val.base y ∈ range p₀.val.base from y.property.resolve_right (not_not.mpr hy)
  exact ⟨x,(embedding j).injective ((map_comp _ _ e x).trans hx)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart
