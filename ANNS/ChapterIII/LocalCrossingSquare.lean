module

public import ANNS.ChapterIII.LocalCrossingWindow

/-! # ANNS III.2.71–72. Pulling back a reduced closed presentation along an open immersion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

open Separation
variable {P Q : SetGerm R x} {c : T ⟶ R} {b : S ⟶ R}

open Depth
variable {k d : ℕ} {E : σ → Set R.space}

variable {u : T ⟶ R} {v : L ⟶ T}

theorem reduced_square (h : IsComplexSpace S) (hr : Reduced S)
    (k : IsComplexSpace L) (kr : Reduced L)
    (hb : ClosedEmbedding.Presentation b) (hv : ClosedEmbedding.Presentation v)
    (u : T ⟶ R) [hu : LocallyRingedSpace.IsOpenImmersion u.val]
    (he : range v.val.base = u.val.base ⁻¹' range b.val.base) :
    Nonempty (IdentityGluing.Square u v b) := by
  have hs : range (v ≫ u).val.base ⊆ range b.val.base :=
    range_subset_iff.mpr fun p => he.le (mem_range_self p)
  obtain ⟨f,hf,_⟩ := StrictBlowup.through hb rfl k kr (v ≫ u) hs
  let _ := OpenLift.mono u
  let _ := hv.mono
  let _ := hb.mono
  have hf' : Mono f := by
    constructor
    intro M i j e
    apply (cancel_mono v).mp
    apply (cancel_mono u).mp
    rw [Category.assoc,Category.assoc,← hf,← Category.assoc,e,Category.assoc]
  let V : Opens S.space := ⟨b.val.base ⁻¹' range u.val.base,
    hu.base_open.isOpen_range.preimage b.val.base.hom.continuous⟩
  have hi (p : L.space) : f.val.base p ∈ V :=
    ⟨v.val.base p,(map_comp _ _ hf p).symm⟩
  have ht : ∀ {N : LocRingSpC}, IsComplexSpace N → Reduced N → ∀ g : N ⟶ S,
      (∀ p, g.val.base p ∈ V) → ∃ w : N ⟶ L, w ≫ f = g := by
    intro N hn rn g hg
    have hr' : range (g ≫ b).val.base ⊆ range u.val.base := range_subset_iff.mpr hg
    let a := OpenLift.factor u (g ≫ b) hr'
    have ea : a ≫ u = g ≫ b := OpenLift.factor_comp _ _ _
    have ha : range a.val.base ⊆ range v.val.base :=
      range_subset_iff.mpr fun p => he.ge ⟨g.val.base p,(map_comp _ _ ea p).symm⟩
    obtain ⟨w,hw,_⟩ := StrictBlowup.through hv rfl hn rn a ha
    exact ⟨w,(cancel_mono b).mp (by rw [Category.assoc,hf,← Category.assoc,hw,ea])⟩
  obtain ⟨ho,eq⟩ := subspace_window h hr V f hi ht
  exact ⟨f,ho,hf,eq⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
