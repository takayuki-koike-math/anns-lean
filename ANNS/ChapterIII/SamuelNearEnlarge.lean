module

public import ANNS.ChapterIII.SamuelNearFinite

/-! # ANNS III.2.71–72. It suffices to bound only the singular points of an open subset -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1120000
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

/-- Enlarge the base by all regular points, extending by the identity.
Only the singular part of the prescribed set needs to fit in a chart. -/
theorem LogNear.enlarge (a : LogNear R K) (h : IsComplexSpace R) (hr : Reduced R)
    (c : W ∩ singular R ⊆ K) : LogNear R W := by
  obtain ⟨T,i,hi,m,d⟩ := a
  let U : Opens R.space := ⟨range i.val.base ∪ (singular R)ᶜ,
    hi.base_open.isOpen_range.union (singular_closed R).isOpen_compl⟩
  let j := inclusion R U
  have w : W ⊆ range j.val.base := by
    rw [OpenLift.incl_range]
    intro y hy
    by_cases b : y ∈ singular R
    · exact Or.inl (m (c ⟨hy,b⟩))
    exact Or.inr b
  have v : range i.val.base ⊆ range j.val.base :=
    subset_union_left.trans (OpenLift.incl_range R U).ge
  obtain ⟨q,hq,e⟩ := sub_open i j v
  refine ⟨_,j,inferInstance,w,d.extend q (space_out j h)
    (ReducedFunctions.reduced_open j hr) ?_⟩
  rw [← SingularLocus.preimage_open j]
  intro y hy
  obtain ⟨x,hx⟩ := show j.val.base y ∈ range i.val.base from
    y.property.resolve_right (not_not.mpr hy)
  exact ⟨x,(embedding j).injective ((map_comp _ _ e x).trans hx)⟩

theorem log_singular (h : IsComplexSpace R) (hr : Reduced R)
    (k : IsCompact (closure (K ∩ singular R))) : LogNear R K :=
  (log_near h hr k).enlarge h hr subset_closure

theorem log_open (h : IsComplexSpace R) (hr : Reduced R)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (k : IsCompact (closure (i.val.base '' singular T))) : HasLog T := by
  rw [← SingularLocus.preimage_open i,image_preimage_eq_range_inter] at k
  exact (log_singular h hr k).pull i Subset.rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart
