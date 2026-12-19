module

public import ANNS.ChapterIII.ClosedDistribution
public import ANNS.ChapterIII.SmoothAsCurrent

/-! # ANNS III.2.114. Closed (p,0)-currents on an open set are exactly closed smooth (p,0)-forms -/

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

open Positivity TensorProduct

theorem closed_read {u : Field (Current Ω) n} (ht : u ∈ forms (Current Ω) n p 0)
    (h : onCurrents Ω .anti u = 0) (J : Index p n) (K : Index 0 n) :
    CR (readCoeff J K u) :=
  closed_component _ ht h ((exteriorBasis n).coord (code J K))

theorem closed_is_smooth {u : Field (Current Ω) n} (ht : u ∈ forms (Current Ω) n p 0)
    (h : onCurrents Ω .anti u = 0) :
    ∃! v : Field (Scalar Ω) n,v ∈ forms (Scalar Ω) n p 0 ∧
      onForms Ω .anti v = 0 ∧ asCurrent Ω v = u := by
  choose a ha using fun (J : Index p n) (K : Index 0 n) ↦ (closed_read ht h J K).holomorphic.exists
  have he : asCurrent Ω (writeCoeffs a) = u := by
    rw [writeCoeffs,map_sum,← formula_93 ht]
    apply Finset.sum_congr rfl
    intro J _
    rw [map_sum]
    exact Finset.sum_congr rfl fun K _ ↦ by rw [(ha J K).2];rfl
  refine ⟨writeCoeffs a,⟨write_mem _,?_,he⟩,fun v hv ↦
    asCurrent_injective Ω (hv.2.2.trans he.symm)⟩
  apply asCurrent_injective
  rw [← asCurrent_derivative,he,h,map_zero]

end ANNS.ChapterIII.LocalDolbeault
