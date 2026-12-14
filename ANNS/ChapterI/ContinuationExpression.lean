module

public import ANNS.ChapterI.ContinuationSystem
public import ANNS.ChapterI.ContinuationHessian

/-! # The real scalar principal system represents the negative of the original complex operator
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.ScalarPrincipal
open SmoothFields SmoothPartials CoordinatePDE EllipticLocal

variable {n r : ℕ} {A : Coefficients n r 2} {x : Chart n} {U : Set (Chart n)}
    {f : Chart n → Fiber r}

theorem system_apply (ho : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hs : NegativeScalar A x) (o : Fin r) :
    (system A o).apply f x = -(applyOperator A f x) := by
  funext p
  have he : applyOperator A f x p = ∑ q,systemEntry A p q (fun y ↦ f y q) x :=
    run_entries A (fun q y ↦ f y q) p x
  change (UniqueContinuation.principal (Pi.basisFun ℝ (Fin n)) (leading A o) f x p +
    middle A x (fderiv ℝ f x) p + lower A x (f x) p) = -(applyOperator A f x p)
  rw [middle_apply,lower_apply,he]
  simp only [fun q ↦ evaluated ho hx hf hs o p q,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,UniqueContinuation.principal,
    Finset.sum_apply,Pi.smul_apply,Complex.real_smul]
  ring

theorem propagates (ho : IsOpen U) (h : SmoothOn A U) (hs : ∀ y ∈ U,NegativeScalar A y)
    (hf : ContDiffOn ℝ ∞ f U) (he : ∀ y ∈ U,applyOperator A f y = 0) :
    UniqueContinuation.Propagates f U := by
  by_cases hn : Nonempty (Fin r)
  · obtain ⟨o⟩ := hn
    refine (system A o).propagates ho (system_regular h hs o) (Carleman.ball_principle _ _) hf ?_
    intro y hy
    rw [system_apply ho hy hf (hs y hy),he _ hy,neg_zero]
  · intro x hx
    obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
    exact ⟨R,hR,hr,fun _ _ _ _ _ ↦ funext fun i ↦ (hn ⟨i⟩).elim⟩

end ANNS.ScalarPrincipal
