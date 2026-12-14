module

public import ANNS.ChapterI.SmoothBundleCover
public import ANNS.ChapterI.LocallyLp

/-! # Almost-everywhere gluing in the actual bundle fibers, toward ANNS I.8.15

Overlap compatibility is the ordinary a.e. equality of the two reconstructed
fiber values, measured in the first chart. A countable null-set union shows
that choosing any covering chart gives the specified local a.e. coordinates.
The resulting section is measurable in every chart, and locally Lp whenever
the input coordinates are. No gluing principle is an external assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)

def rawLocalValue (f : C.Index → E → Fin r → ℂ) (j : C.Index) (x : M) : B x :=
  (C.trivialization j).symmₗ ℂ x (f j (C.chart j x))

def rawGlue (f : C.Index → E → Fin r → ℂ) (x : M) : B x :=
  C.rawLocalValue f (C.covers x).choose x

def sectionCoordinate (s : ∀ x,B x) (j : C.Index) (y : E) : Fin r → ℂ :=
  (C.trivialization j).linearMapAt ℂ ((C.chart j).symm y) (s ((C.chart j).symm y))

def overlap (j k : C.Index) : Set E := ((C.chart j).symm.trans (C.chart k)).source

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

def AECompatible (f : C.Index → E → Fin r → ℂ) : Prop :=
  ∀ j k,∀ᵐ y ∂μ.restrict (C.overlap j k),
    C.rawLocalValue f j ((C.chart j).symm y)=C.rawLocalValue f k ((C.chart j).symm y)

/-- The global representative has the prescribed coordinates modulo chartwise a.e. equality. -/
theorem rawGlue_coordinate_ae (f : C.Index → E → Fin r → ℂ) (hf : C.AECompatible μ f)
    (j : C.Index) : C.sectionCoordinate (C.rawGlue f) j =ᵐ[μ.restrict (C.chart j).target] f j := by
  have hj (k : C.Index) : ∀ᵐ y ∂μ.restrict (C.chart j).target,
      y ∈ C.overlap j k →
        C.rawLocalValue f j ((C.chart j).symm y)=C.rawLocalValue f k ((C.chart j).symm y) := by
    apply (ae_restrict_iff' ((C.chart j).symm.trans (C.chart k)).open_source.measurableSet).mp
    rw [Measure.restrict_restrict ((C.chart j).symm.trans (C.chart k)).open_source.measurableSet,
      inter_eq_left.mpr (show ((C.chart j).symm.trans (C.chart k)).source ⊆
        (C.chart j).target from inter_subset_left)]
    exact hf j k
  have hall := (ae_all_iff.mpr hj)
  filter_upwards [hall,ae_restrict_mem (C.chart j).open_target.measurableSet] with y hy hyt
  let x := (C.chart j).symm y
  let k := (C.covers x).choose
  have hxk : x ∈ (C.chart k).source := (C.covers x).choose_spec
  have hk : y ∈ C.overlap j k := ⟨hyt,hxk⟩
  have he : C.rawGlue f x=C.rawLocalValue f j x := (hy k hk).symm
  change (C.trivialization j).linearMapAt ℂ x (C.rawGlue f x)=f j y
  rw [he]
  change (C.trivialization j).linearMapAt ℂ x ((C.trivialization j).symmₗ ℂ x (f j (C.chart j x)))=_
  rw [(C.trivialization j).linearMapAt_symmₗ (C.source_subset j ((C.chart j).map_target hyt)),
    (C.chart j).right_inv hyt]

theorem rawGlue_coordinate_aestronglyMeasurable
    (f : C.Index → E → Fin r → ℂ) (hf : C.AECompatible μ f)
    (hm : ∀ j i,AEStronglyMeasurable (fun y ↦ f j y i) (μ.restrict (C.chart j).target))
    (j : C.Index) (i : Fin r) :
    AEStronglyMeasurable (fun y ↦ C.sectionCoordinate (C.rawGlue f) j y i)
      (μ.restrict (C.chart j).target) :=
  (hm j i).congr ((C.rawGlue_coordinate_ae μ f hf j).symm.mono (fun _ h ↦ congrFun h i))

theorem rawGlue_coordinate_localLp (f : C.Index → E → Fin r → ℂ) (hf : C.AECompatible μ f)
    (p : ℝ≥0∞) (hp : ∀ j i,LocalLp.On (fun y ↦ f j y i) p μ (C.chart j).target)
    (j : C.Index) (i : Fin r) :
    LocalLp.On (fun y ↦ C.sectionCoordinate (C.rawGlue f) j y i) p μ (C.chart j).target :=
  (hp j i).congr ((C.rawGlue_coordinate_ae μ f hf j).symm.mono (fun _ h ↦ congrFun h i))

/-- Uniqueness is equality in the actual fibers, a.e. in every chart. -/
theorem rawGlue_unique_ae (f : C.Index → E → Fin r → ℂ) (hf : C.AECompatible μ f)
    (s : ∀ x,B x)
    (hs : ∀ j,C.sectionCoordinate s j =ᵐ[μ.restrict (C.chart j).target] f j)
    (j : C.Index) : ∀ᵐ y ∂μ.restrict (C.chart j).target,
      s ((C.chart j).symm y)=C.rawGlue f ((C.chart j).symm y) := by
  filter_upwards [(hs j).trans (C.rawGlue_coordinate_ae μ f hf j).symm,
    ae_restrict_mem (C.chart j).open_target.measurableSet] with y hy hyt
  have hh := congrArg ((C.trivialization j).symmₗ ℂ ((C.chart j).symm y)) hy
  simpa only [sectionCoordinate,(C.trivialization j).symmₗ_linearMapAt
    (C.source_subset j ((C.chart j).map_target hyt))] using hh

end ANNS.SmoothBundle.CoordinateCover
