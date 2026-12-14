module

public import ANNS.ChapterI.NativeCubeIntegralCohomology
public import ANNS.ChapterI.DiffeomorphicCubeCurrents
public import ANNS.ChapterI.ChartPoincare
public import Mathlib.Analysis.Convex.Contractible

/-! # I.8.47 for an actual native diffeomorphism to the cube

Both ordinary and compactly supported cohomology are computed, in all
dimensions including zero. The compact top-degree isomorphism is exactly
the intrinsic oriented integral, with no unproved chart or measure adapter.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.CompactCube

theorem standardDomain_convex (n : ℕ) : Convex ℝ (standardDomain n : Set (Fin n → ℝ)) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Ioo (𝕜 := ℝ) (0 : ℝ) 1 (hx i) (hy i) ha hb hab

theorem standardDomain_contractible (n : ℕ) : ContractibleSpace (standardDomain n) :=
  (standardDomain_convex n).contractibleSpace ⟨fun _ ↦ 1/2,fun _ ↦ by constructor <;> norm_num⟩

end ANNS.CompactCube

namespace ANNS.DiffeomorphicCube

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (f : M ≃ₘ^∞⟮𝓘(ℝ,Fin n → ℝ),𝓘(ℝ,Fin n → ℝ)⟯ CompactCube.standardDomain n)

abbrev chart := DiffeomorphismChart.chart _ (CompactCube.standardDomain_nonempty n) f

omit [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] in
theorem chart_contractible : ContractibleSpace (ChartScalarReconstruction.targetOpen (chart f)) := by
  rw [DiffeomorphismChart.targetOpen_eq]
  exact CompactCube.standardDomain_contractible n

def ordinaryZeroEquiv : ManifoldDeRham.Cohomology A 0 ≃ₗ[ℂ] ℂ :=
  ChartOpenForms.zeroCohomologyEquiv A (chart f)
    (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f) (DiffeomorphismChart.chart_source _ _ f)
    (by rw [DiffeomorphismChart.chart_target]; exact (CompactCube.standardDomain_convex n).isPreconnected)
    (fun _ ↦ 1/2) (by rw [DiffeomorphismChart.chart_target]; intro i; constructor <;> norm_num)

include f in
theorem ordinary_positive (p : ℕ) : Subsingleton (ManifoldDeRham.Cohomology A (p+1)) := by
  let := chart_contractible f
  exact ChartOpenForms.contractible_positive_subsingleton A (chart f)
    (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f) (DiffeomorphismChart.chart_source _ _ f)

variable [T2Space M] (K : CompactExhaustion M)

def compactTopEquiv : ManifoldCompactDeRham.Cohomology A K n ≃ₗ[ℂ] ℂ :=
  FullChart.compactIntegralEquiv A (chart f) (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f)
    (DiffeomorphismChart.chart_source _ _ f) (DiffeomorphismChart.targetOpen_eq _ _ f) K

include f in
theorem compact_off_top (p : ℕ) (hp : p ≠ n) : Subsingleton (ManifoldCompactDeRham.Cohomology A K p) :=
  ManifoldCompactCube.off_top_subsingleton A (chart f)
    (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f) (DiffeomorphismChart.chart_source _ _ f)
    (DiffeomorphismChart.targetOpen_eq _ _ f) K p hp

variable [SigmaCompactSpace M]

def integral : ManifoldCurrents.Current A K n :=
  FullChart.integrationCurrent (chart f) A (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f)
    (DiffeomorphismChart.chart_source _ _ f) (Pi.basisFun ℝ (Fin n)) volume K

theorem compactTopEquiv_integral (η : ManifoldCompactDeRham.cycles A K n) :
    compactTopEquiv A f K (ManifoldCompactDeRham.classOf A K n η)=integral A f K η.val :=
  FullChart.compactIntegralEquiv_intrinsic A (chart f)
    (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f) (DiffeomorphismChart.chart_source _ _ f)
    (DiffeomorphismChart.targetOpen_eq _ _ f) K η

theorem integral_zero_iff_boundary (η : ManifoldCompactDeRham.cycles A K n) :
    integral A f K η.val=0 ↔ η ∈ ManifoldCompactDeRham.boundaries A K n :=
  FullChart.integral_zero_iff_boundary A (chart f)
    (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f) (DiffeomorphismChart.chart_source _ _ f)
    (DiffeomorphismChart.targetOpen_eq _ _ f) K η

theorem exists_integral_one : ∃ η : ManifoldCompactDeRham.cycles A K n,integral A f K η.val=1 :=
  FullChart.exists_integral_representative A (chart f)
    (DiffeomorphismChart.chart_mem_maximalAtlas _ _ f) (DiffeomorphismChart.chart_source _ _ f)
    (DiffeomorphismChart.targetOpen_eq _ _ f) K 1

theorem integral_one_generator (η : ManifoldCompactDeRham.cycles A K n)
    (hη : integral A f K η.val=1) (q : ManifoldCompactDeRham.Cohomology A K n) :
    q=(compactTopEquiv A f K q) • ManifoldCompactDeRham.classOf A K n η := by
  apply (compactTopEquiv A f K).injective
  rw [map_smul,compactTopEquiv_integral,hη]
  simp

end ANNS.DiffeomorphicCube
