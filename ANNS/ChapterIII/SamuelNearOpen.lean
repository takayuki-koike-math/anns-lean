module

public import ANNS.ChapterIII.SamuelComponentPieces

/-! # ANNS III.2.71–72. Desingularization near prescribed sets and proper shrinking -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 940000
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

/-- A single finite desingularization on an open neighborhood of K. -/
def Near (R : LocRingSpC) (K : Set R.space) : Prop :=
  ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
    K ⊆ range i.val.base ∧ SheetCover.Resolves T (singular T)

theorem Near.open_part (a : Near T (π.val.base ⁻¹' K))
    [LocallyRingedSpace.IsOpenImmersion π.val] (w : K ⊆ range π.val.base) :
    Near R K := by
  obtain ⟨S,v,h,k,t⟩ := a
  refine ⟨S,v ≫ π,comp_open _ _,?_,t⟩
  intro x hx
  obtain ⟨y,rfl⟩ := w hx
  obtain ⟨z,rfl⟩ := k hx
  exact ⟨z,rfl⟩

theorem Near.regular (h : IsComplexSpace R) (hr : Reduced R) (a : K ⊆ Reduction.regular R) :
    Near R K := by
  let j := inclusion R (smoothOpen R)
  have e : K ⊆ range j.val.base := a.trans (OpenLift.incl_range R (smoothOpen R)).ge
  have t := space_out j h
  have r := ReducedFunctions.reduced_open j hr
  have g : IsComplexManifold (R.restrict (smoothOpen R)) := by
    apply (manifold_iff_nonSingular t).mpr
    intro x
    by_contra d
    have b : x ∈ singular _ := d
    rw [← SingularLocus.preimage_open j] at b
    exact b x.property
  exact ⟨_,j,inferInstance,e,_,𝟙 _,0,g,Steps.identity t r _⟩

theorem shrink_base (p : IsProperMap π.val.base)
    [a : LocallyRingedSpace.IsOpenImmersion j.val]
    (w : π.val.base ⁻¹' K ⊆ range j.val.base) :
    ∃ U : Opens R.space, K ⊆ U ∧ π.val.base ⁻¹' (U : Set R.space) ⊆ range j.val.base := by
  let Z := π.val.base '' (range j.val.base)ᶜ
  have c : IsClosed Z := p.isClosedMap _ a.base_open.isOpen_range.isClosed_compl
  refine ⟨⟨Zᶜ,c.isOpen_compl⟩,?_,?_⟩
  · rintro _ hk ⟨x,hx,rfl⟩
    exact hx (w hk)
  intro y hy
  by_contra hn
  exact hy ⟨y,hn,rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart
