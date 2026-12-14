module

public import ANNS.ChapterI.EllipticWeakWeights
public import ANNS.ChapterI.SobolevKernelComparison

/-! # Support of differential operators in the bundle model

Coordinate derivatives are local, so support does not grow when the operator is applied.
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
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))


def InChart (j : C.Index) (K : Set (Chart n)) (s : C.compatible) : Prop :=
  ∀ p ∉ (C.chart j).symm '' K, C.glue s p = 0

theorem coordinate_inChart (j : C.Index) {K : Set (Chart n)} {s : C.compatible}
    (hs : C.InChart j K s) (a : Fin r) (y : Chart n) (hy : y ∉ K)
    (hk : K ⊆ (C.chart j).target) : C.coordinateValue s j y a = 0 := by
  by_cases ht : y ∈ (C.chart j).target
  · have hn : (C.chart j).symm y ∉ (C.chart j).symm '' K := by
      rintro ⟨z,hz,he⟩
      exact hy (((C.chart j).symm.injOn (hk hz) ht he) ▸ hz)
    have he := C.coordinate_glue s j ht
    rw [hs _ hn,map_zero] at he
    exact congrFun he.symm a
  · exact (s.val j a).property.2 _ ht

theorem differential_local_zero {m : ℕ} (Q : C.DifferentialOperator m)
    {s : C.compatible} {p : M} (hs : ∀ᶠ q in 𝓝 p,C.glue s q = 0) : C.glue (Q.map s) p = 0 := by
  obtain ⟨j,hj⟩ := C.covers p
  let y := C.chart j p
  have hy := (C.chart j).map_source hj
  have ht : Tendsto (C.chart j).symm (𝓝 y) (𝓝 p) := by
    simpa only [y,(C.chart j).left_inv hj] using
      ((C.chart j).symm.continuousAt hy).tendsto
  have hz (a : Fin r) : y ∉ tsupport (fun z ↦ C.coordinateValue s j z a) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [ht.eventually hs,(C.chart j).open_target.mem_nhds hy] with z hz hu
    change (s.val j a).val z = 0
    have he := C.coordinate_glue s j hu
    rw [hz,map_zero] at he
    exact congrFun he.symm a
  have he : C.coordinateValue (Q.map s) j y = 0 := by
    rw [Q.expression _ _ _ hy]
    ext a
    apply Finset.sum_eq_zero
    intro z _
    apply Finset.sum_eq_zero
    intro b _
    have hh : diff (canonicalWord z.2) (fun t ↦ C.coordinateValue s j t b) y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hz b (diff_support _ _ h)
    exact mul_eq_zero_of_right _ hh
  rw [C.glue_eq _ _ hj]
  change (C.trivialization j).symmₗ ℂ p (C.coordinateValue (Q.map s) j y) = 0
  rw [he,map_zero]

theorem InChart.differential [T2Space M] {m : ℕ} {C : CoordinateCover (E := Fin n → ℝ) (r := r) B}
    {j : C.Index} {K : Set (Chart n)} {s : C.compatible} (hs : C.InChart j K s)
    (Q : C.DifferentialOperator m) (hK : IsCompact K) (hk : K ⊆ (C.chart j).target) :
    C.InChart j K (Q.map s) := by
  intro p hp
  apply C.differential_local_zero Q
  have h := hK.image_of_continuousOn ((C.chart j).continuousOn_symm.mono hk)
  filter_upwards [h.isClosed.isOpen_compl.mem_nhds hp] with q hq
  exact hs q hq

end ANNS.SmoothBundle.CoordinateCover
