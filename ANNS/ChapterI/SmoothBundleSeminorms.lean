module

public import ANNS.ChapterI.SmoothBundleSupported
public import ANNS.ChapterI.MultiIndexSeminorms
public import ANNS.ChapterI.TVSBoundedness

/-! # Coordinate multiindex seminorms of bundle sections, toward ANNS I.8.17

The established multiindex family is transported through actual bundle
coordinates and restricted to the fixed-support subspace. This proves the
countable coordinate-family description. Reducing it to formula (28)'s finite
compact pieces of the support is a separate remaining estimate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open SmoothFunctions

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)

def coordinateProjection (j : C.Index) (i : Fin r) :
    C.compatible →L[ℂ] Space (C.chart j).open_target (C.compact j) :=
  (ContinuousLinearMap.proj i : (Fin r → Space (C.chart j).open_target (C.compact j))
    →L[ℂ] Space (C.chart j).open_target (C.compact j)).comp
      ((ContinuousLinearMap.proj j : C.Family →L[ℂ]
        (Fin r → Space (C.chart j).open_target (C.compact j))).comp C.compatible.subtypeL)

abbrev SeminormIndex := Σ _j : C.Index, Σ _i : Fin r, ℕ × ℕ

variable {d : ℕ} (b : Module.Basis (Fin d) ℝ E)

/-- The maximum of genuine coordinate partials of total degree at most m on one chart compact. -/
def coordinateSeminorm (a : C.SeminormIndex) : Seminorm ℂ C.compatible :=
  (annsSeminorm b (C.chart a.1).open_target (C.compact a.1) a.2.2).comp
    (C.coordinateProjection a.1 a.2.1).toLinearMap

theorem coordinateSeminorm_apply (a : C.SeminormIndex) (f : C.compatible) :
    C.coordinateSeminorm b a f =
      annsSeminorm b (C.chart a.1).open_target (C.compact a.1) a.2.2 (f.val a.1 a.2.1) := rfl

/-- These actual coordinate multiindex seminorms generate the smooth section topology. -/
theorem withCoordinateSeminorms : WithSeminorms (C.coordinateSeminorm b) := by
  have hp := withSeminorms_pi (fun j : C.Index ↦ withSeminorms_pi
    (fun _i : Fin r ↦ withANNSseminorms b (C.chart j).open_target (C.compact j)))
  exact Topology.IsInducing.subtypeVal.withSeminorms (f := C.compatible.subtype) hp

def supportedSeminorm (K : Set M) (a : C.SeminormIndex) : Seminorm ℂ (C.supported K) :=
  (C.coordinateSeminorm b a).comp (C.supported K).subtype

theorem supported_withSeminorms (K : Set M) : WithSeminorms (C.supportedSeminorm b K) :=
  Topology.IsInducing.subtypeVal.withSeminorms (f := (C.supported K).subtype)
    (C.withCoordinateSeminorms b)

theorem supportedSeminorm_continuous (K : Set M) (a : C.SeminormIndex) :
    Continuous (C.supportedSeminorm b K a) :=
  (C.supported_withSeminorms b K).continuous_seminorm a

theorem supported_bounded_iff (K : Set M) (A : Set (C.supported K)) :
    TVS.Bounded A ↔ ∀ a, BddAbove (C.supportedSeminorm b K a '' A) :=
  TVS.bounded_iff_seminorm_bddAbove (C.supported_withSeminorms b K) A

omit b in
theorem compatible_subsingleton_of_rank_zero (hr : r = 0) : Subsingleton C.compatible := by
  subst r
  infer_instance

end ANNS.SmoothBundle.CoordinateCover
