module

public import ANNS.ChapterI.EllipticChartVolume

/-! # Riemannian volume exists uniquely on arbitrary countably charted manifolds

Disjointify the chart sources. Local equality on every overlap gives the maximal-atlas formula for the sum of restricted measures.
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
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)

open RiemannianDensity
open scoped Bundle
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]
    [MeasurableSpace M] [BorelSpace M]

include C in
theorem globalVolume_exists : ∃ μ : Measure M,IsRiemannianVolume n μ := by
  classical
  cases isEmpty_or_nonempty C.Index with
  | inl h =>
    refine ⟨0,?_⟩
    intro c _ s hs _
    have h0 : s = ∅ := eq_empty_of_forall_notMem fun x _ ↦ isEmptyElim (C.covers x).choose
    simp [inChart,h0]
  | inr h =>
    let := C.countable
    obtain ⟨a,ha⟩ := exists_surjective_nat C.Index
    let U := fun i ↦ (C.chart (a i)).source
    let V := disjointed U
    have hm : ∀ i,MeasurableSet (V i) :=
      MeasurableSet.disjointed (fun i ↦ (C.chart (a i)).open_source.measurableSet)
    have hc : (⋃ i,V i) = univ := by
      rw [show V = disjointed U by rfl,iUnion_disjointed]
      apply eq_univ_of_forall
      intro x
      obtain ⟨j,hj⟩ := C.covers x
      obtain ⟨i,rfl⟩ := ha j
      exact mem_iUnion.mpr ⟨i,hj⟩
    refine ⟨Measure.sum (fun i ↦ (chartVolume (C.chart (a i))).restrict (V i)),?_⟩
    intro c hcm s hs hsc
    have he : (⋃ i,s ∩ V i) = s := by rw [← inter_iUnion,hc,inter_univ]
    have hp : Pairwise (fun i k ↦ Disjoint (s ∩ V i) (s ∩ V k)) := fun _ _ hne ↦
      (disjoint_disjointed U hne).mono inter_subset_right inter_subset_right
    rw [Measure.sum_apply _ hs,← chartVolume_apply hs]
    refine Eq.trans ?_ (congrArg (chartVolume c) he)
    rw [measure_iUnion hp (fun i ↦ hs.inter (hm i))]
    apply tsum_congr
    intro i
    rw [Measure.restrict_apply hs]
    exact chartVolume_change (C.chart_smooth (a i)) hcm (hs.inter (hm i))
      (inter_subset_right.trans (disjointed_le U i)) (inter_subset_left.trans hsc)

def globalVolume : Measure M := C.globalVolume_exists.choose

theorem globalVolume_spec : IsRiemannianVolume n C.globalVolume :=
  C.globalVolume_exists.choose_spec

theorem globalVolume_unique {μ : Measure M} (hμ : IsRiemannianVolume n μ) :
    C.globalVolume = μ := C.riemannianVolume_unique C.globalVolume_spec hμ

end ANNS.SmoothBundle.CoordinateCover
