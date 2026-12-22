module

public import ANNS.ChapterIII.SeparationRegular

/-! # ANNS III.2.71–72. The singular locus of the reduced union of a finite selection -/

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

abbrev defining (D : ι → Set R.space) (A : Finset ι) := vanishing R (selected D A)
abbrev unionSpace (D : ι → Set R.space) (A : Finset ι) := (defining D A).object
abbrev embed (D : ι → Set R.space) (A : Finset ι) := (defining D A).inclusionMap

theorem complex (h : Boundary D) (A : Finset ι) : IsComplexSpace (unionSpace D A) :=
  (Reduction.canonical h.space (h.hypersurface A).2.1).2.1

theorem red (h : Boundary D) (A : Finset ι) : Reduced (unionSpace D A) :=
  (Reduction.canonical h.space (h.hypersurface A).2.1).2.2.1

theorem embed_range (h : Boundary D) (A : Finset ι) :
    range (embed D A).val.base = selected D A :=
  (defining D A).inclusion_range.trans (support_vanishing (h.hypersurface A).2.1)

theorem member (h : Boundary D) (p : (unionSpace D A).space) :
    (embed D A).val.base p ∈ selected D A := (embed_range h A).le ⟨p,rfl⟩

theorem regular_iff (h : Boundary D) (p : (unionSpace D A).space) :
    p ∈ regular (unionSpace D A) ↔ (embed D A).val.base p ∉ seam D A := by
  apply Iff.trans _ (smooth_iff h (member h p))
  exact exists_congr fun _ => (SmoothLocus.at_iff (A := selected D A) p).symm

theorem singular_eq (h : Boundary D) (A : Finset ι) :
    singular (unionSpace D A) = (embed D A).val.base ⁻¹' seam D A := by
  ext p
  exact (not_congr (regular_iff h p)).trans not_not

theorem smooth_union (h : Boundary D) (he : seam D A = ∅) :
    IsComplexManifold (unionSpace D A) :=
  (manifold_iff_nonSingular (complex h A)).mpr fun p => (regular_iff h p).mpr (by rw [he]; simp)

theorem no_seam (h : Boundary D) (hm : IsComplexManifold (unionSpace D A)) :
    seam D A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨p,rfl⟩ := (embed_range h A).ge (seam_subset hz)
  exact (regular_iff h p).mp (hm.chart p) hz

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation
