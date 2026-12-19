module

public import ANNS.ChapterIII.CurrentLocalPotential
public import ANNS.ChapterIII.WeakComparison
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.TotallyBounded

/-! # ANNS III.2.118. Weak integration in a complete locally convex space via finite sets of tests -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

namespace Regularization
open Plurisubharmonic Plurisubharmonic.Mollifier Plurisubharmonic.Representation

set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable {E : Type} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
    [LocallyConvexSpace ℝ E] [ContinuousSMul ℝ E] [CompleteSpace E]

theorem pettis {F : H n → E} (hf : Continuous F) (hc : HasCompactSupport F) :
    ∃ u : E, ∀ L : E →L[ℝ] ℂ,L u = ∫ z,L (F z) := by
  let s := tsupport F
  have ht : volume s ≠ ⊤ := hc.measure_lt_top.ne
  have eq (L : E →L[ℝ] ℂ) : (∫ z in s,L (F z)) = ∫ z,L (F z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport hz,map_zero]
  by_cases hs : volume s = 0
  · exact ⟨0,fun L ↦ by rw [← eq,setIntegral_measure_zero _ hs,map_zero]⟩
  let K := closure (convexHull ℝ (range F))
  have hk : IsCompact K := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(hc.isCompact_range hf).totallyBounded.convexHull.closure,isClosed_closure.isComplete⟩
  have hv : Convex ℝ K := (convex_convexHull ℝ (range F)).closure
  let B (L : E →L[ℝ] ℂ) := {u : E | L u = ⨍ z in s,L (F z)}
  suffices (K ∩ ⋂ L, B L).Nonempty by
    obtain ⟨u,_,hu⟩ := this
    refine ⟨volume.real s • u,fun L ↦ ?_⟩
    have h : L u = ⨍ z in s,L (F z) := mem_iInter.mp hu L
    rw [map_smul,h,measure_smul_setAverage _ ht,eq]
  apply hk.inter_iInter_nonempty B (fun L ↦ isClosed_eq L.continuous continuous_const)
  intro t
  let P : E →L[ℝ] (t → ℂ) := ContinuousLinearMap.pi fun L ↦ L.val
  have hi : IntegrableOn (fun z ↦ P (F z)) s :=
    ((P.continuous.comp hf).integrable_of_hasCompactSupport
      (hc.comp_left (map_zero P))).integrableOn
  have he : (⨍ z in s,P (F z)) ∈ P '' K :=
    (hv.linear_image P.toLinearMap).set_average_mem (hk.image P.continuous).isClosed hs ht
      (Eventually.of_forall fun z ↦ ⟨F z,subset_closure
        (subset_convexHull ℝ (range F) (mem_range_self z)),rfl⟩) hi
  obtain ⟨u,hu,e⟩ := he
  refine ⟨u,hu,mem_iInter.mpr fun L ↦ mem_iInter.mpr fun hL ↦ ?_⟩
  let Q : (t → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj ⟨L,hL⟩
  change Q (P u) = ⨍ z in s,L (F z)
  rw [e,setAverage_eq,setAverage_eq,map_smul,← Q.integral_comp_comm hi]
  rfl

end Regularization

end ANNS.ChapterIII.LocalDolbeault
