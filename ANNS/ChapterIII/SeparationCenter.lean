module

public import ANNS.ChapterIII.SeparationSpace

/-! # ANNS III.2.71–72. Smooth closed centers inside the singular set of the union -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation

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

theorem smooth_inside {J : DefiningIdeal R} (hz : Smooth R Z) (hs : Z ⊆ range J.inclusionMap.val.base) :
    Smooth J.object (J.inclusionMap.val.base ⁻¹' Z) := by
  let E : Set J.base := J.j ⁻¹' Z
  have he : J.j '' E = Z := image_preimage_eq_of_subset hs
  refine ⟨analytic_preimage hz.1 J.inclusionMap,fun p hp => ?_⟩
  obtain ⟨n,hn⟩ := hz.2 _ hp
  refine ⟨n,(SmoothLocus.closed_iff J E p).mp ?_⟩
  rw [he]
  exact hn

def center (D : ι → Set R.space) (A C : Finset ι) : Set (unionSpace D A).space :=
  (embed D A).val.base ⁻¹' stratum D C

theorem stratum_seam (hc : C ⊆ A) (hn : 2 ≤ C.card) :
    stratum D C ⊆ seam D A := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hn
  exact fun _ hz => ⟨i,hc hi,j,hc hj,hij,hz _ hi,hz _ hj⟩

theorem center_singular (h : Boundary D) (hc : C ⊆ A) (hn : 2 ≤ C.card) :
    center D A C ⊆ singular (unionSpace D A) := by
  rw [singular_eq h]
  exact preimage_mono (stratum_seam hc hn)

theorem center_smooth (h : Boundary D) (hc : C ⊆ A) (hn : 2 ≤ C.card) :
    Smooth (unionSpace D A) (center D A C) :=
  smooth_inside (J := defining D A) (h.regular (Finset.card_pos.mp (by omega : 0 < C.card))).1
    ((stratum_seam hc hn).trans (seam_subset.trans (embed_range h A).ge))

theorem center_dense (h : Boundary D) (hc : C ⊆ A) (hn : 2 ≤ C.card) :
    Dense (center D A C)ᶜ :=
  (SingularLocus.dense (complex h A) (red h A)).mono fun _ hp he => center_singular h hc hn he hp

theorem center_image (h : Boundary D) (hc : C ⊆ A) (hn : 2 ≤ C.card) :
    (embed D A).val.base '' center D A C = stratum D C :=
  image_preimage_eq_of_subset ((stratum_seam hc hn).trans (seam_subset.trans (embed_range h A).ge))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
