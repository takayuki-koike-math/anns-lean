module

public import ANNS.ChapterI.EllipticBundleResidual
public import ANNS.ChapterI.EllipticDifferenceBounds

/-! # From the bundle equation to all finite differences on a refined chart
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

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))


variable (R : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)

theorem bundle_controlled_differences (hm : 0 < m) {s : ℕ → C.compatible} {f : C.compatible}
    {u : C.SobolevSpace P (0+m)}
    (hs : Tendsto (fun t ↦ C.sobolevInclusion P (0+m) (s t)) atTop (𝓝 u))
    (hr : C.RapidEquation P Q s f)
    (i : R.Index) (j : P.Index) (he : R.chart i = P.chart j)
    {U : Set (Chart n)} (hU : IsOpen U) (hk : C.sobolevCarrier R i ⊆ U)
    (hu : U ⊆ C.weightWindow P j)
    (hw : WindowEstimate (Q.coefficients (P.chart j)) U) (a : Fin r) :
    ControlledDifferences (fun t ↦ C.sobolevCoordinate R (s t) i a) := by
  intro σ hσ w
  have ht : U ⊆ (C.chart (P.chart j)).target := hu.trans inter_subset_left
  let F := fun b t y ↦ C.coordinateValue (σ t • s t) (P.chart j) y b
  let g := fun b y ↦ C.coordinateValue f (P.chart j) y b
  have hf (b : Fin r) : LocalJets U m (F b) := by
    intro K hK hK'
    exact (C.local_scaled_sequence P hs hσ j b hu K hK hK').lower (by omega)
  have hc : (fun t x ↦ σ t * C.sobolevCoordinate R (s t) i a x) =
      (fun t x ↦ C.extendedWeight R i x * F a t x) := by
    funext t x
    have h := C.extendedWeight_scaled R i a (s t) (σ t) x
    rw [he] at h
    exact h.symm
  dsimp only
  rw [hc]
  exact local_system_differences (F := F) (g := g) hU hm
    (fun z b d ↦ (Q.smooth _ z b d).mono ht) hw
    (fun b t ↦ ((σ t • s t).val (P.chart j) b).property.1.mono ht) hf hσ
    (fun b ↦ (f.val (P.chart j) b).property.1.mono ht)
    (fun b ↦ C.local_scaled_residual P Q hr hσ j b hu)
    (C.extendedWeight_smooth R i) (C.extendedWeight_compact R i)
    ((C.extendedWeight_support R i).trans hk) w a

end ANNS.SmoothBundle.CoordinateCover
