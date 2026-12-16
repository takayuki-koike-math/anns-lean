module

public import ANNS.ChapterIII.SequenceIdeal
public import ANNS.ChapterIII.DiskIdeal

/-! # ANNS III.1.38. Cyclic stalks are insufficient for local finite generation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Vanishing
open Filter Set
open scoped Topology
open Oka.AnalyticSheaf Holomorphic Coherence
open Oka (HolGerm germAt)
variable {Ω : Opens ℂ} {p : Ω} {S : Set ℂ}

/-- In fact every closed set in the plane has principal vanishing stalks. -/
theorem idealAt_principal (hS : IsClosed S) (p : Ω) :
    ∃ f : HolGerm ℂ, idealAt S p = Ideal.span {f} := by
  by_cases h : p.val ∈ S
  · by_cases fr : ∃ᶠ z in 𝓝[≠] p.val, z ∈ S
    · exact ⟨0,(idealAt_cluster fr).trans Ideal.span_singleton_zero.symm⟩
    · have he : ∀ᶠ z in 𝓝[≠] p.val, z ∉ S := not_frequently.mp fr
      have iso : ∀ᶠ z in 𝓝 p.val, z ∈ S → z = p.val := by
        filter_upwards [eventually_nhdsWithin_iff.mp he] with z hz
        exact fun hs ↦ by_contra fun hn ↦ hz hn hs
      exact ⟨_,idealAt_isolated h iso⟩
  · exact ⟨1,(idealAt_outside (p := p)
      (hS.isOpen_compl.eventually_mem h)).trans Ideal.span_singleton_one.symm⟩

theorem cyclic (hS : IsClosed S) (p : Ω) :
    ∃ t : fiber (vanish Ω S) p, ∀ y, ∃ c : ringAt (sheaf Ω) p, c • t = y := by
  obtain ⟨f,hf⟩ := idealAt_principal hS p
  have hm : f ∈ idealAt S p := hf.symm ▸ Ideal.mem_span_singleton_self _
  obtain ⟨t,ht⟩ := mem_idealAt.mp hm
  refine ⟨t,fun y ↦ ?_⟩
  have hy : stalkEquiv p (toScalar S p y) ∈ idealAt S p := mem_idealAt.mpr ⟨y,rfl⟩
  rw [hf,Ideal.mem_span_singleton'] at hy
  obtain ⟨c,hc⟩ := hy
  refine ⟨(stalkEquiv p).symm c,toScalar_injective S p ((stalkEquiv p).injective ?_)⟩
  rw [map_smul,smul_eq_mul,map_mul,RingEquiv.apply_symm_apply,ht,hc]

theorem finite_stalk (hS : IsClosed S) (p : Ω) :
    Module.Finite (ringAt (sheaf Ω) p) (fiber (vanish Ω S) p) := by
  obtain ⟨t,h⟩ := cyclic hS p
  have e : Submodule.span (ringAt (sheaf Ω) p) {t} = ⊤ :=
    Submodule.eq_top_iff'.mpr (fun y ↦ Submodule.mem_span_singleton.mpr (h y))
  exact Module.Finite.of_fg_top (e ▸ Submodule.fg_span (finite_singleton t))

def Counterexample (S : Set ℂ) : Prop :=
  (∀ p : plane, ∃ f : HolGerm ℂ, idealAt S p = Ideal.span {f}) ∧
  (∀ p : plane, Module.Finite (ringAt (sheaf plane) p) (fiber (vanish plane S) p)) ∧
  (∀ s : Sec (vanish plane S) ⊤, s = 0) ∧
  ¬ LocallyFinitelyGenerated (vanish plane S) ∧ ¬ Coherent (vanish plane S)

end ANNS.ChapterIII.Vanishing

namespace ANNS.ChapterIII
open Vanishing
/-- ANNS v1.2, Example III.1.38 (i) and (ii), pp.386–387. -/
theorem example_1_38 : Counterexample sequenceSet ∧ Counterexample disk := by
  have hc : IsClosed disk := Metric.isClosed_closedBall
  exact ⟨⟨idealAt_principal sequenceSet_closed,finite_stalk sequenceSet_closed,
    sequence_entire_zero,fun h ↦ sequence_not_finite (h _),example_1_38_i⟩,
    ⟨idealAt_principal hc,finite_stalk hc,disk_entire_zero,
      fun h ↦ disk_not_finite (a := 1) norm_one (h _),example_1_38_ii⟩⟩

end ANNS.ChapterIII
