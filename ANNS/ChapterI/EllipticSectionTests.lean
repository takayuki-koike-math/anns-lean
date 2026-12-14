module

public import ANNS.ChapterI.EllipticSectionSupport
public import ANNS.ChapterI.LocalL2SmoothReconstruction
public import ANNS.ChapterI.EllipticBundleWeights

/-! # Lifting compact chart tests to genuine smooth bundle sections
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
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

theorem lift_local_test (i : P.Index) {K : Set (Chart n)} (hk : K ⊆ C.weightWindow P i)
    (hK : IsCompact K) (ψ : Fin r → Chart n → ℂ)
    (hψ : ∀ a,ContDiff ℝ ∞ (ψ a)) (hs : ∀ a,tsupport (ψ a) ⊆ K) :
    ∃ f : C.compatible, C.InChart (P.chart i) K f ∧
      ∀ a, (fun y ↦ C.coordinateValue f (P.chart i) y a) = ψ a := by
  let φ := fun a y ↦ ψ a y * (C.weightFunction P i y)⁻¹
  have hφ (a) : ContDiff ℝ ∞ (φ a) := by
    have hi : ContDiffOn ℝ ∞ (fun y ↦ (C.weightFunction P i y)⁻¹) (C.weightWindow P i) :=
      ((C.weightFunction_smooth P i).mono inter_subset_left).inv
        (fun _ hx ↦ C.weightFunction_ne P i hx)
    exact (compact_multiplier (C.weightWindow_open P i) (hψ a)
      (hK.of_isClosed_subset (isClosed_tsupport _) (hs a)) ((hs a).trans hk) hi).1
  let f := C.sectionFamily (C.weightedLocalSmoothSection P i φ hφ)
  have he (p : M) : C.glue f p = C.weightedLocalLift P i φ p :=
    congrArg (fun s : ContMDiffSection 𝓘(ℝ,Chart n) (Fin r → ℂ) ∞ B ↦ s p)
      (C.glue_sectionFamily (C.weightedLocalSmoothSection P i φ hφ))
  have hz (a) (y : Chart n) (hy : y ∉ K) : ψ a y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hs a h))
  have hv : C.InChart (P.chart i) K f := by
    intro p hp
    rw [he]
    by_cases ht : p ∈ tsupport (P.weight i)
    · have hn : C.chart (P.chart i) p ∉ K :=
        fun h ↦ hp ⟨_,h,(C.chart _).left_inv (P.subordinate _ ht)⟩
      have hh : (fun a ↦ φ a (C.chart (P.chart i) p)) = 0 :=
        funext fun a ↦ by simp [φ,hz a _ hn]
      rw [weightedLocalLift,hh,map_zero,smul_zero]
    · exact C.weightedLocalLift_zero P i φ ht
  refine ⟨f,hv,?_⟩
  intro a
  funext y
  by_cases hy : y ∈ K
  · have ht := (hk hy).1
    have hh := congrFun (C.coordinate_glue f (P.chart i) ht) a
    rw [he] at hh
    refine hh.symm.trans ?_
    change C.sectionCoordinate (C.weightedLocalLift P i φ) (P.chart i) y a = _
    rw [C.weightedLocalLift_coordinate P i φ ht]
    change C.weightFunction P i y * (ψ a y * (C.weightFunction P i y)⁻¹) = _
    rw [mul_left_comm,mul_inv_cancel₀ (C.weightFunction_ne P i (hk hy)),mul_one]
  · exact (C.coordinate_inChart _ hv _ _ hy (hk.trans inter_subset_left)).trans (hz a y hy).symm

end ANNS.SmoothBundle.CoordinateCover
