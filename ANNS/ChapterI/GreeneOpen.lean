module

public import ANNS.ChapterI.GreeneDense

/-! # Openness of a uniform jet-separation condition on compact parameter sets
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

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup H] [Module ℝ H] {k : ℕ} {K : Set E} {T : E → H →ₗ[ℝ] ℝ}
variable [TopologicalSpace H] [IsTopologicalAddGroup H] [ContinuousSMul ℝ H]
    {D : Set (Fin k → H)}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [ContinuousSMul ℝ H] in
theorem open_good (a : Fin k → H) (hc : IsCompact K)
    (ht : ContinuousOn (fun z : E × H ↦ T z.1 z.2) (K ×ˢ univ)) :
    IsOpen (Good K T a D) := by
  let := isCompact_iff_compactSpace.mp hc
  let W : Set (D × K) := {z | ∃ i,T z.2.val (a i + z.1.val i) ≠ 0}
  have hw : IsOpen W := by
    unfold W
    rw [ofPred_exists]
    refine isOpen_iUnion (fun i ↦ isOpen_ne_fun ?_ continuous_const)
    exact ht.comp_continuous (f := fun z : D × K ↦ (z.2.val,a i + z.1.val i))
      ((continuous_subtypeVal.comp continuous_snd).prodMk (continuous_const.add
        ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)))) (fun z ↦ ⟨z.2.property,mem_univ _⟩)
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨u,v,hu,_,hpu,hv,hh⟩ := generalized_tube_lemma (isCompact_singleton (x := p))
    (isCompact_univ (X := K)) hw (by
      rintro ⟨q,x⟩ ⟨hq,_⟩
      change q = p at hq
      subst q
      exact hp x.val x.property)
  exact ⟨u,fun q hq x hx ↦ hh (show (q,(⟨x,hx⟩ : K)) ∈ u ×ˢ v from ⟨hq,hv (mem_univ _)⟩),
    hu,hpu rfl⟩

end ANNS.GreeneWu
