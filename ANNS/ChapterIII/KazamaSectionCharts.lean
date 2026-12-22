module

public import ANNS.ChapterIII.KazamaSections

/-! # ANNS III.2.199. An actual section on a chart or intersection gives the product-domain functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}

def readCell (U : Opens ℂ) (p : 0 < r) (j : R ≤ ‖a‖*r) :
    O A hu (region A hu (cell U p j)) ≃ₗ[ℂ] Band U r R where
  toFun := readPatch A hu _ p (R:=R) (U:=U) (fun _ hx => in_region A hu (cell U p j) hx)
  map_add' := map_add _
  map_smul' := map_smul _
  invFun f := realize A hu (cell U p j) (regular_rep f)
  left_inv f := by
    apply extO
    rintro ⟨_,x,hx,rfl⟩
    rw [realize_eval A hu (cell U p j) _ hx]
    exact (read_eq _ ⟨x,hx⟩).symm.trans (readPatch_apply A hu p _ f ⟨x,hx⟩)
  right_inv f := by
    apply band_ext
    intro x
    rw [readPatch_apply,realize_eval A hu (cell U p j) _ x.property,read_eq]

def pieces (U : Opens ℂ) :
    (O A hu (firstRegion A hu U) × O A hu (secondRegion A hu U)) ≃ₗ[ℂ] E0 A U :=
  (readCell A hu U A.pos A.width.le).prodCongr (readCell A hu U A.mpos (top_bound A))

theorem rep_first (f : O A hu (firstRegion A hu U) × O A hu (secondRegion A hu U))
    (h : x ∈ patch U A.l A.M) :
    rep (pieces A hu U f).1 x = pointValue A hu f.1 ⟨π A hu x,⟨x,h,rfl⟩⟩ :=
  (read_eq (pieces A hu U f).1 ⟨x,h⟩).symm.trans (before_eq A hu f.1 ⟨x,h,rfl⟩)

theorem rep_second (f : O A hu (firstRegion A hu U) × O A hu (secondRegion A hu U))
    (h : x ∈ patch U A.m A.top) :
    rep (pieces A hu U f).2 x = pointValue A hu f.2 ⟨π A hu x,⟨x,h,rfl⟩⟩ :=
  (read_eq (pieces A hu U f).2 ⟨x,h⟩).symm.trans (before_eq A hu f.2 ⟨x,h,rfl⟩)

variable (c : Circular U)

theorem mid_maps (U : Opens ℂ) :
    MapsTo (π A hu) (patch U A.m A.M) (intersection A hu U) := by
  intro x h
  exact ⟨⟨x,⟨⟨A.lm.trans h.1.1,h.1.2⟩,h.2⟩,rfl⟩,
    ⟨x,⟨⟨h.1.1,h.1.2.trans A.max_lt_top⟩,h.2⟩,rfl⟩⟩

include c in
theorem seam_maps : MapsTo (π A hu) (patch U A.l A.h) (intersection A hu U) := by
  rw [intersection_eq A hu c]
  exact fun _ hx => ⟨_,Or.inr hx,rfl⟩

def overlaps : O A hu (intersection A hu U) →ₗ[ℂ] E1 A U :=
  (readPatch A hu _ A.mpos (mid_maps A hu U)).prod (readPatch A hu _ A.pos (seam_maps A hu c))

theorem read_mid (f : O A hu (intersection A hu U)) (x : patch U A.m A.M) :
    readBand (overlaps A hu c f).1 x =
      pointValue A hu f ⟨π A hu x.val,mid_maps A hu U x.property⟩ :=
  before_eq A hu f _

theorem read_seam (f : O A hu (intersection A hu U)) (x : patch U A.l A.h) :
    readBand (overlaps A hu c f).2 x =
      pointValue A hu f ⟨π A hu x.val,seam_maps A hu c x.property⟩ :=
  before_eq A hu f _

theorem overlap_inj : Injective (overlaps A hu c) := by
  intro f g e
  apply extO
  rintro ⟨v,hv⟩
  have k : v ∈ region A hu (joint A U) := (intersection_eq A hu c) ▸ hv
  obtain ⟨x,(h|h),rfl⟩ := k
  · exact (read_mid A hu c f ⟨x,h⟩).symm.trans (by rw [e,read_mid])
  exact (read_seam A hu c f ⟨x,h⟩).symm.trans (by rw [e,read_seam])

end ANNS.ChapterIII.Kazama.Suspension
