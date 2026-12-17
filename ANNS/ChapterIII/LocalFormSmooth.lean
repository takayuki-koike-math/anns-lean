module

public import ANNS.ChapterIII.MultiplyForms

/-! # ANNS III.2.17. Locality of the finite smooth exterior algebra. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

theorem smooth_coordinate (v : Local U) (d : Alg n →ₗ[ℂ] ℂ) :
    ContDiffOn ℝ ∞ (fun z ↦ d (evaluate U z v)) U := by
  induction v using TensorProduct.inductionOn with
  | tmul a w =>
    simp only [evaluate_basic,map_smul]
    exact a.property.1.smul contDiffOn_const
  | add v w hv hw =>
    simp only [map_add]
    exact hv.add hw

theorem realize_local (f : H n → Alg n)
    (h : ∀ z ∈ U, ∃ (W : Opens (H n)) (w : Local W),
      z ∈ W ∧ f =ᶠ[𝓝 z] fun y ↦ evaluate W y w) :
    ∃ v : Local U, ∀ z ∈ U, evaluate U z v = f z := by
  have he (d : Alg n →ₗ[ℂ] ℂ) : ContDiffOn ℝ ∞ (d ∘ f) U := by
    intro z hz
    obtain ⟨W,w,hw,hf⟩ := h z hz
    have hd := (smooth_coordinate w d).contDiffAt (W.isOpen.mem_nhds hw)
    exact (hd.congr_of_eventuallyEq (hf.fun_comp d)).contDiffWithinAt
  obtain ⟨v,hv⟩ := (scalarTable U).vector (fun z ↦ f z.val) (fun d ↦
    ⟨ofSmooth (d ∘ f) (he d),fun z ↦ (ofSmooth_eq (d ∘ f) (he d) z.property).eq_of_nhds⟩)
  exact ⟨v,fun z hz ↦ hv ⟨z,hz⟩⟩

theorem evaluate_type {v : Local U} (hv : v ∈ forms (Scalar U) n p q) (hx : x ∈ U) :
    ofType p q (evaluate U x v) :=
  (scalarTable U).type_iff.mp hv ⟨x,hx⟩

end ANNS.ChapterIII.Bidegree.WithFrame
