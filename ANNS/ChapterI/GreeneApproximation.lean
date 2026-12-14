module

public import ANNS.ChapterI.GreeneLocalDirection

/-! # I.8.66 — C⁰ approximation of a single local germ suffices for each direction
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
open Module

open EllipticLocal CoordinatePDE

variable {n m : ℕ} {U K : Set (Chart n)} {A : Coefficients n 1 m}
variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}
variable {φ : Chart n → M}

def LocalApprox (H : Submodule ℝ C(M,ℝ)) (φ : Chart n → M) (U : Set (Chart n))
    (x v : Chart n) : Prop :=
  ∃ K : Set (Chart n),IsCompact K ∧ K ⊆ U ∧ x ∈ interior K ∧
    ∃ g : Chart n → ℝ,ContinuousOn g K ∧ fderiv ℝ g x v ≠ 0 ∧
      ∀ ε : ℝ,0 < ε → ∃ f : H,∀ y ∈ K,|f.val (φ y) - g y| < ε

theorem LocalApprox.separate (ha : SmoothCoefficients U A) (he : ∀ x ∈ U,EllipticAt A x)
    (hφ : ContinuousOn φ U) (h : ∀ f : H,Solves A U φ f.val)
    {x v : Chart n} (hl : LocalApprox H φ U x v) :
    ∃ f : H,fderiv ℝ (f.val ∘ φ) x v ≠ 0 := by
  classical
  obtain ⟨K,hK,hk,hx,g,hg,hd,ha'⟩ := hl
  let := isCompact_iff_compactSpace.mp hK
  let q : C(K,M) := ⟨K.domRestrict φ,(hφ.mono hk).domRestrict⟩
  let w : C(K,ℝ) := ⟨K.domRestrict g,hg.domRestrict⟩
  let ψ : Chart n → K := fun y ↦ if hy : y ∈ K then ⟨y,hy⟩ else ⟨x,interior_subset hx⟩
  have hψ (y) (hy : y ∈ interior K) : (ψ y).val = y := by
    simp [ψ,interior_subset hy]
  have hc : ContinuousOn ψ (interior K) := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    exact continuousOn_id.congr hψ
  refine direction_on_compact q isOpen_interior (interior_subset.trans hk) ha he h hc
    (fun y hy ↦ congrArg φ (hψ y hy)) hx w ?_ ?_
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨f,hf⟩ := ha' (ε/2) (by positivity)
    refine ⟨_,mem_range_self f,?_⟩
    rw [dist_comm]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (ContinuousMap.dist_le (half_pos hε).le).mpr
    intro y
    rw [Real.dist_eq]
    exact (hf y.val y.property).le
  · have hw : w ∘ ψ =ᶠ[𝓝 x] g := by
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      exact congrArg g (hψ y hy)
    rwa [hw.fderiv_eq]

end ANNS.GreeneWu
