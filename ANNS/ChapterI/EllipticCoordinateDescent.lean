module

public import ANNS.ChapterI.EllipticLocalSection

/-! # Smooth columns that agree after trivialization give one global smooth section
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

def WithinChart (j : C.Index) (v : Chart n → Fiber r) (s : C.compatible) (U : Set M) :=
  ∀ x ∈ U,C.coordinateValue s j (C.chart j x) = v (C.chart j x)

theorem coordinates_ext {s t : C.compatible}
    (h : ∀ j,EqOn (C.coordinateValue s j) (C.coordinateValue t j) (C.chart j).target) :
    s = t := by
  apply C.glue_injective
  funext x
  obtain ⟨j,hj⟩ := C.covers x
  rw [C.glue_eq _ j hj,C.glue_eq _ j hj]
  exact congrArg ((C.trivialization j).symmₗ ℂ x) (h j ((C.chart j).map_source hj))

variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
variable [T2Space M]

theorem coordinates_descend (v : C.Index → Chart n → Fiber r)
    (hv : ∀ j,ContDiffOn ℝ ∞ (v j) (C.chart j).target)
    (h : ∀ j k s t U, IsOpen U → U ⊆ (C.chart j).source → U ⊆ (C.chart k).source →
      C.WithinChart j (v j) s U → C.WithinChart k (v k) t U → ∀ x ∈ U,C.glue s x = C.glue t x) :
    ∃ f : C.compatible,∀ j,EqOn (C.coordinateValue f j) (v j) (C.chart j).target := by
  let u : C.Family := fun j a ↦
    ⟨(C.chart j).target.indicator (fun y ↦ v j y a),
      (contDiffOn_pi.mp (hv j) a).congr fun _ hy ↦ indicator_of_mem hy _,
      fun _ hy ↦ indicator_of_notMem hy _⟩
  have hu (j) {y} (hy : y ∈ (C.chart j).target) : (fun a ↦ (u j a).val y) = v j y :=
    funext fun a ↦ indicator_of_mem hy (fun z ↦ v j z a)
  have ht : u ∈ C.compatible := by
    rintro j k ⟨x,hj,hk⟩
    obtain ⟨s,U,hU,hx,h1,hs⟩ := C.extend_germ j (v j) (hv j) hj
    obtain ⟨t,V,hV,hy,h2,ht⟩ := C.extend_germ k (v k) (hv k) hk
    have he := h j k s t _ (hU.inter hV) (inter_subset_left.trans h1)
      (inter_subset_right.trans h2) (fun z hz ↦ hs z hz.1) (fun z hz ↦ ht z hz.2) x ⟨hx,hy⟩
    rw [C.glue_eq s j hj,C.glue_eq t k hk] at he
    have hw (i : C.Index) (hi : x ∈ (C.chart i).source) (f : C.compatible)
        (hf : C.coordinateValue f i (C.chart i x) = v i (C.chart i x)) :
        C.localValue u i x = C.localValue f.val i x :=
      congrArg ((C.trivialization i).symmₗ ℂ x) ((hu i ((C.chart i).map_source hi)).trans hf.symm)
    exact (hw j hj s (hs x hx)).trans (he.trans (hw k hk t (ht x hy)).symm)
  exact ⟨⟨u,ht⟩,fun j _ hy ↦ hu j hy⟩

end ANNS.SmoothBundle.CoordinateCover
