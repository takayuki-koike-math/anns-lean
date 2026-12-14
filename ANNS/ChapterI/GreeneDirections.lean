module

public import ANNS.ChapterI.GreeneResidual

/-! # Rescale a dense sequence to a compact family detecting every nonzero continuous linear functional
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

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]

def Detects (S : Set H) : Prop :=
  ∀ T : H →ₗ[ℝ] ℝ,Continuous T → (∃ h,T h ≠ 0) → ∃ h ∈ S,T h ≠ 0

theorem compact_directions [ContinuousSMul ℝ H] [FirstCountableTopology H] [SeparableSpace H] :
    ∃ S : Set H,IsCompact S ∧ (0 : H) ∈ S ∧ Detects S := by
  obtain ⟨u,hu⟩ := exists_dense_seq H
  obtain ⟨U,hU⟩ := (𝓝 (0 : H)).exists_antitone_basis
  have hh (i : ℕ) : ∃ t : ℝ,t ≠ 0 ∧ t • u i ∈ U i := by
    have ht : Tendsto (fun t : ℝ ↦ t • u i) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ t • u i) := by fun_prop
      rw [← zero_smul ℝ (u i)]
      exact hcont.continuousWithinAt.tendsto
    obtain ⟨t,ht₁,ht₂⟩ := Filter.nonempty_of_mem (inter_mem self_mem_nhdsWithin (ht (hU.mem i)))
    exact ⟨t,(show 0 < t from ht₁).ne',ht₂⟩
  choose t ht hmem using hh
  have htend : Tendsto (fun i ↦ t i • u i) atTop (𝓝 0) := by
    refine hU.toHasBasis.tendsto_right_iff.mpr ?_
    intro i _
    filter_upwards [eventually_ge_atTop i] with j hj
    exact hU.antitone hj (hmem j)
  refine ⟨_,htend.isCompact_insert_range,mem_insert _ _,?_⟩
  rintro T hT ⟨h,hh⟩
  obtain ⟨i,hi⟩ := hu.exists_mem_open (isOpen_ne_fun hT (continuous_const (y := (0 : ℝ)))) ⟨h,hh⟩
  refine ⟨_,mem_insert_of_mem _ (mem_range_self i),?_⟩
  rw [map_smul,smul_eq_mul]
  exact mul_ne_zero (ht i) hi

end ANNS.GreeneWu
