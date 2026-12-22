module

public import ANNS.ChapterIII.SerreLiftedNets

/-! # ANNS III.2.132. A totally bounded lift through an open surjection. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4900
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E F : Type} [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
    [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F]

variable [CompleteSpace E] [T2Space F]

/-- The same approximants both lift each point and give finite nets for the entire lift. -/
theorem lift_with_basis (π : E →+ F) (c : Continuous π) (s : Surjective π)
    (o : IsOpenMap π) {U : ℕ → Set E} (u : (𝓝 (0 : E)).HasAntitoneBasis U)
    (add : ∀ n, U (n+1) + U (n+1) ⊆ U n) (cl : ∀ n, closure (U (n+1)) ⊆ U n)
    {K : Set F} (h : TotallyBounded K) :
    ∃ D : Set E, TotallyBounded D ∧ K ⊆ π '' D := by
  classical
  obtain ⟨b,fin,step,e⟩ := lifted_nets π s o u add h
  choose y hy using fun x : K => cauchySeq_tendsto_of_complete
    (ANNS.FrechetOpen.cauchySeq_of_small_increments u add (fun n => b n x) (fun n => step n x))
  refine ⟨range y,totallyBounded_iff_subset_finite_iUnion_nhds_zero.mpr ?_,?_⟩
  · intro V hV
    obtain ⟨n,hn⟩ := u.mem_iff.mp hV
    refine ⟨range (b (n+1)),fin _,?_⟩
    rintro _ ⟨x,rfl⟩
    refine mem_iUnion₂.mpr ⟨_,mem_range_self x,mem_vadd_set.mpr ⟨y x-b (n+1) x,hn (cl n ?_),?_⟩⟩
    · apply mem_closure_of_tendsto ((hy x).sub tendsto_const_nhds)
      filter_upwards [eventually_ge_atTop (n+1)] with m hm
      exact ANNS.FrechetOpen.difference_mem U (fun j => mem_of_mem_nhds (u.mem j))
        add (fun j => b j x) (fun j => step j x) hm
    · change b (n+1) x + (y x - b (n+1) x) = y x
      abel
  · intro z hz
    let x : K := ⟨z,hz⟩
    refine ⟨_,mem_range_self x,?_⟩
    have ht : Tendsto (fun n => z - π (b n x)) atTop (𝓝 (0 : F)) := by
      intro V hV
      obtain ⟨n,hn⟩ := u.mem_iff.mp
        (c.continuousAt.preimage_mem_nhds (show V ∈ 𝓝 (π 0) by rwa [map_zero]))
      change ∀ᶠ m in atTop, z - π (b m x) ∈ V
      filter_upwards [eventually_ge_atTop n] with m hm
      obtain ⟨w,hw,ew⟩ := e m x
      change x.val - π (b m x) ∈ V
      rw [← ew]
      exact hn (u.antitone hm hw)
    have he : z - π (y x) = 0 := tendsto_nhds_unique
      (((continuous_const.sub c).tendsto _).comp (hy x)) ht
    exact (sub_eq_zero.mp he).symm

end ANNS.ChapterIII.SupportDuality

