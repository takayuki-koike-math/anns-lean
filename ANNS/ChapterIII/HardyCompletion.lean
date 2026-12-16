module

public import ANNS.ChapterI.Topology
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # ANNS III.1.27. The completion and the Banach contraction argument -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open UniformSpace

section Metric
variable {A : Type*} [MetricSpace A] {C : ℝ≥0} {T : A → A}

/-- There is a unique extension to the completion with exactly the same Lipschitz bound. -/
theorem remark_1_27_extension (hT : LipschitzWith C T) :
    ∃! F : Completion A → Completion A, LipschitzWith C F ∧
      ∀ x : A, F x = (T x : Completion A) := by
  refine ⟨Completion.map T,⟨hT.completion_map,Completion.map_coe hT.uniformContinuous⟩,?_⟩
  exact fun _ h ↦ (Completion.map_unique h.1.uniformContinuous (fun x ↦ (h.2 x).symm)).symm

/-- The map is defined on the original space, but the fixed point may only exist
in its completion. The same limit is obtained from every starting value. -/
theorem remark_1_27_fixedPoint [Nonempty A] (hT : LipschitzWith C T) (hC : C < 1) :
    ∃ x : Completion A, Completion.map T x = x ∧
      (∀ y, Completion.map T y = y → y = x) ∧
      ∀ y, Tendsto (fun n : ℕ ↦ (Completion.map T)^[n] y) atTop (𝓝 x) := by
  let _ : Nonempty (Completion A) := Nonempty.map ((↑) : A → Completion A) inferInstance
  exact ANNS.ChapterI.theorem_3_8 _ (K := C) ⟨hC,hT.completion_map⟩

end Metric

variable {𝕜 A B : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]

theorem bound_completion (T : A →L[𝕜] B) {C : ℝ} (h : ∀ x, ‖T x‖ ≤ C * ‖x‖)
    (x : Completion A) : ‖T.completion x‖ ≤ C * ‖x‖ := by
  refine Completion.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro a
  simpa only [ContinuousLinearMap.completion_apply_coe,Completion.norm_coe] using h a

/-- Passing the two identities following III.1.27 to the completion.
P, Q, M correspond to truncation, tail division, and multiplication by w^N. -/
theorem tail_identities (P Q M : A →L[𝕜] A) (hs : ∀ x, x = P x + M (Q x))
    (hq : ∀ x, Q (M x) = x) (x : Completion A) :
    x = P.completion x + M.completion (Q.completion x) ∧ Q.completion (M.completion x) = x := by
  refine Completion.induction_on x
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))) ?_
  intro a
  simp only [ContinuousLinearMap.completion_apply_coe,← Completion.coe_add,← hs,hq,and_self]

theorem tail_kernel (P Q M : A →L[𝕜] A) (hs : ∀ x, x = P x + M (Q x))
    (hq : ∀ x, Q (M x) = x) (x : Completion A) :
    Q.completion x = 0 ↔ x = P.completion x := by
  have e := (tail_identities P Q M hs hq x).1
  constructor
  · intro h
    simpa only [h,map_zero,add_zero] using e
  · intro h
    have ez := (add_eq_left.mp (e.symm.trans h))
    rw [← (tail_identities P Q M hs hq (Q.completion x)).2,ez,map_zero]

end ANNS.ChapterIII.Hardy
