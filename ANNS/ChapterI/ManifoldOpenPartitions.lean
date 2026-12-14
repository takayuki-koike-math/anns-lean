module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Instances.Real

/-! # Actual subordinate partitions on a union of manifold opens

The weights are constructed with mathlib, smooth on the open union, and
locally zero away from the corresponding member of the cover.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ManifoldOpenPartitions

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem open_projection (U : Opens M) (y₀ : U) :
    ∃ r : M → U,ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ r U ∧ ∀ y : U,r y.val=y := by
  classical
  let r : M → U := fun z ↦ if hz : z ∈ U then ⟨z,hz⟩ else y₀
  have hri (y : U) : r y.val=y := by
    dsimp only [r]
    rw [dite_eq_left y.property]
  have he : EqOn (Subtype.val ∘ r) id U := by
    intro z hz
    change z ∈ U at hz
    change (r z).val=z
    dsimp only [r]
    rw [dite_eq_left hz]
  have hr : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ r U := by
    intro z hz
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U r U z).mp
    exact (contMDiffOn_id.congr he) z hz
  exact ⟨r,hr,hri⟩

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

theorem two_partition (U V : Opens M) :
    ∃ ρ σ : M → ℝ,ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ ρ (U ⊔ V) ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ σ (U ⊔ V) ∧
      (∀ x ∈ U ⊔ V,ρ x+σ x=1) ∧
      (∀ x ∈ U ⊔ V,x ∉ U → ρ=ᶠ[𝓝 x] 0) ∧
      (∀ x ∈ U ⊔ V,x ∉ V → σ=ᶠ[𝓝 x] 0) := by
  classical
  let := ChartedSpace.secondCountable_of_sigmaCompact E M
  by_cases hn : ((U ⊔ V : Opens M) : Set M).Nonempty
  · obtain ⟨a,ha⟩ := hn
    let W : Opens M := U ⊔ V
    let : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace E W
    obtain ⟨r,hr,hri⟩ := open_projection (E := E) W ⟨a,ha⟩
    let O : Bool → Set W := fun b ↦ Subtype.val ⁻¹' (if b then (U : Set M) else V)
    have ho : ∀ b,IsOpen (O b) := by
      intro b
      cases b
      · exact V.isOpen.preimage continuous_subtypeVal
      · exact U.isOpen.preimage continuous_subtypeVal
    have hc : (univ : Set W) ⊆ ⋃ b,O b := by
      intro x _
      rcases x.property with hx | hx
      · exact mem_iUnion.mpr ⟨true,hx⟩
      · exact mem_iUnion.mpr ⟨false,hx⟩
    obtain ⟨P,hP⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) isClosed_univ O ho hc
    refine ⟨fun x ↦ P true (r x),fun x ↦ P false (r x),
      (P true).contMDiff.comp_contMDiffOn hr,(P false).contMDiff.comp_contMDiffOn hr,?_,?_,?_⟩
    · intro x _
      simpa [add_comm] using P.sum_finsupport' (r x) (mem_univ _) (Finset.subset_univ _)
    · intro x hx hxU
      have hz : r x ∉ tsupport (P true) := by
        intro hs
        have h := hP true hs
        rw [hri ⟨x,hx⟩] at h
        exact hxU h
      have hrx : ContinuousAt r x := (hr x hx).continuousWithinAt.continuousAt (W.isOpen.mem_nhds hx)
      exact (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto hrx
    · intro x hx hxV
      have hz : r x ∉ tsupport (P false) := by
        intro hs
        have h := hP false hs
        rw [hri ⟨x,hx⟩] at h
        exact hxV h
      have hrx : ContinuousAt r x := (hr x hx).continuousWithinAt.continuousAt (W.isOpen.mem_nhds hx)
      exact (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto hrx
  · refine ⟨0,0,contMDiffOn_const,contMDiffOn_const,?_,?_,?_⟩ <;>
      intro x hx <;> exact (hn ⟨x,hx⟩).elim

structure Partition (U V : Opens M) where
  left : M → ℂ
  right : M → ℂ
  left_smooth : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ left (U ⊔ V)
  right_smooth : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ right (U ⊔ V)
  sum_one : ∀ x ∈ U ⊔ V,left x+right x=1
  left_zero : ∀ x ∈ U ⊔ V,x ∉ U → left=ᶠ[𝓝 x] 0
  right_zero : ∀ x ∈ U ⊔ V,x ∉ V → right=ᶠ[𝓝 x] 0

def partition (U V : Opens M) : Partition (E := E) U V := Classical.choice (by
  obtain ⟨ρ,σ,hρ,hσ,h1,hρ0,hσ0⟩ := two_partition (E := E) U V
  refine ⟨⟨fun x ↦ (ρ x : ℂ),fun x ↦ (σ x : ℂ),
    Complex.ofRealCLM.contMDiff.comp_contMDiffOn hρ,
    Complex.ofRealCLM.contMDiff.comp_contMDiffOn hσ,?_,?_,?_⟩⟩
  · intro x hx
    rw [← Complex.ofReal_add,h1 x hx,Complex.ofReal_one]
  · intro x hx hn
    filter_upwards [hρ0 x hx hn] with y hy
    change ρ y=0 at hy
    simp only [hy,Complex.ofReal_zero,Pi.zero_apply]
  · intro x hx hn
    filter_upwards [hσ0 x hx hn] with y hy
    change σ y=0 at hy
    simp only [hy,Complex.ofReal_zero,Pi.zero_apply])

end ANNS.ManifoldOpenPartitions
