module

public import ANNS.ChapterI.CompactFormInclusions
public import ANNS.ChapterI.VectorTestFunctionTopology
public import ANNS.ChapterI.TestComplexScalarContinuity

/-! # Continuous extension by zero and relative smooth cutoffs on test forms

A cutoff need only be smooth on the input domain. Compact support of the
input proves smoothness of the product outside that domain. Relative
vanishing of the cutoff gives a fixed compact output support at each stage.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactFormInclusion
open CompactDeRham

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U W : Opens E) {p : ℕ}

theorem inclusion_continuous (h : U ≤ W) : Continuous (inclusion (F := F) (p := p) U W h) := by
  apply (TestFunction.continuous_iff_continuous_comp (inclusion (F := F) (p := p) U W h)).mpr
  intro K hK
  exact (TestFunction.ofSupportedInCLM ℂ (hK.trans h)).continuous

def inclusionCLM (h : U ≤ W) : Space (F := F) U p →L[ℂ] Space (F := F) W p :=
  ⟨inclusion U W h,inclusion_continuous U W h⟩

variable (ρ : E → ℝ) (hρ : ContDiffOn ℝ ∞ ρ W)
    (hzero : ∀ x ∈ W,x ∉ U → ρ=ᶠ[𝓝 x] 0)

include hρ in
omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem relative_weight_smooth (η : Space (F := F) W p) : ContDiff ℝ ∞ (fun x ↦ ρ x • η x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ W
  · exact ((hρ x hx).contDiffAt (W.isOpen.mem_nhds hx)).smul (η.contDiff.contDiffAt)
  · have hz : (η : E → _) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp
      (fun ht ↦ hx (η.tsupport_subset ht))
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp only [Pi.zero_apply] at hy
    rw [hy,smul_zero]

include hzero in
omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem relative_weight_support (η : Space (F := F) W p) : tsupport (fun x ↦ ρ x • η x) ⊆ U := by
  intro x hx
  have hxW := η.tsupport_subset ((tsupport_smul_subset_right ρ η) hx)
  by_contra hxU
  have hρx : x ∉ tsupport ρ := notMem_tsupport_iff_eventuallyEq.mpr (hzero x hxW hxU)
  exact hρx ((tsupport_smul_subset_left ρ η) hx)

def relativeWeighted : Space (F := F) W p →ₗ[ℂ] Space (F := F) U p where
  toFun η := ⟨fun x ↦ ρ x • η x,relative_weight_smooth W ρ hρ η,
    η.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right ρ η),
    relative_weight_support U W ρ hzero η⟩
  map_add' η ζ := by
    apply TestFunction.ext
    intro x
    exact smul_add _ _ _
  map_smul' z η := by
    apply TestFunction.ext
    intro x
    change ρ x • (z • η x)=z • (ρ x • η x)
    exact smul_comm (ρ x) z (η x)

variable [CompleteSpace F]

theorem relativeWeighted_continuous : Continuous (relativeWeighted (F := F) (p := p) U W ρ hρ hzero) := by
  apply VectorTestFunctions.continuous_of_fixedSupport
  · intro K hKW
    let L : Compacts E := ⟨(K : Set E) ∩ tsupport ρ,K.isCompact.inter_right (isClosed_tsupport ρ)⟩
    refine ⟨L,?_,?_⟩
    · intro x hx
      by_contra hxU
      exact (notMem_tsupport_iff_eventuallyEq.mpr (hzero x (hKW hx.1) hxU)) hx.2
    · intro η x hx
      exact ⟨η.tsupport_subset ((tsupport_smul_subset_right ρ η) hx),
        (tsupport_smul_subset_left ρ η) hx⟩
  · intro K hKW x
    exact (continuous_eval_const x).const_smul (ρ x)

def relativeWeightedCLM : Space (F := F) W p →L[ℂ] Space (F := F) U p :=
  ⟨relativeWeighted U W ρ hρ hzero,relativeWeighted_continuous U W ρ hρ hzero⟩

theorem relativeWeightedCLM_apply (η : Space (F := F) W p) (x : E) :
    relativeWeightedCLM U W ρ hρ hzero η x=ρ x • η x := rfl

end ANNS.CompactFormInclusion
