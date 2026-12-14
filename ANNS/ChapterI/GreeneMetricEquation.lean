module

public import ANNS.ChapterI.GreeneMetricChart
public import ANNS.ChapterI.GreeneHarmonicCoordinates
public import ANNS.ChapterI.GreeneDensityAction

/-! # Converting the metric equation to the canonical scalar system
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace Beltrami
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

variable (n) in
def model (a : M) : Divergence.Model (chartOp n a) (chartAt (Chart n) a).target :=
  Classical.choice ((good n a).model_exists (chartAt (Chart n) a).open_target)

variable (n M) in
def equation : ScalarEquation M n 2 where
  op a := (model n a).A
  smooth a := (model n a).smooth
  elliptic a _ hy := (model n a).elliptic (good n a) hy

theorem solves_iff {V : Set (Chart n)} {u : Chart n → ℝ} (ho : IsOpen V)
    (hs : V ⊆ (chartAt (Chart n) a).target) :
    (equation n M).kernel.SolvesOn a V u ↔
      ContDiffOn ℝ ∞ u V ∧ EqOn ((chartOp n a).delta u) 0 V := by
  exact and_congr_right fun hu ↦ (model n a).zero_iff (good n a) ho hs hu

variable (n M) in
theorem local_directions : (equation n M).kernel.LocalDirections := by
  intro a x hx v hv
  obtain ⟨V,ho,hx',hs,f,hf,hz,he⟩ := (good n a).direction (chartAt (Chart n) a).open_target hx hv
  exact ⟨V,ho,hx',hs,f,(solves_iff ho hs).mpr ⟨hf,hz⟩,he⟩

theorem harmonic_chart (hy : y ∈ (chartAt (Chart n) a).target) :
    ∃ e : OpenPartialHomeomorph (Chart n) (Chart n),y ∈ e.source ∧
      e.source ⊆ (chartAt (Chart n) a).target ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      fderiv ℝ e y = ContinuousLinearMap.id ℝ (Chart n) ∧
      ∀ i : Fin n,(equation n M).kernel.SolvesOn a e.source (fun z ↦ e z i) := by
  obtain ⟨e,hx,hs,hf,hg,he,hz⟩ := (good n a).coordinates (chartAt (Chart n) a).open_target hy
  exact ⟨e,hx,hs,hf,hg,he,fun i ↦ (solves_iff e.open_source hs).mpr
    ⟨contDiffOn_pi.mp hf i,hz i⟩⟩

end Beltrami

end ANNS.GreeneWu
