module

public import ANNS.ChapterIII.CompactPettis

/-! # ANNS III.2.118. Jointly smooth families with fixed support are continuous in the test function topology -/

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

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem smooth_jet {F : Y → H n → ℂ} (hf : ContDiff ℝ ∞ (uncurry F)) (i : ℕ) :
    ContDiff ℝ ∞ (fun p : Y × H n ↦ iteratedFDeriv ℝ i (F p.1) p.2) := by
  induction i with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ (H n) ℂ).symm.contDiff.comp hf
  | succ i ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    have h : ContDiff ℝ ∞ (uncurry (fun p : Y × H n ↦ iteratedFDeriv ℝ i (F p.1))) :=
      ih.comp (show ContDiff ℝ ∞ (fun q : (Y × H n) × H n ↦ (q.1.1,q.2)) by fun_prop)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) ↦ H n) ℂ).symm.contDiff.comp
      (h.fderiv (n := ∞) contDiff_snd (by simp))

abbrev Stage (K : Compacts (H n)) := ContDiffMapSupportedIn (H n) ℂ ⊤ K

theorem continuous_stage [ProperSpace Y] {K : Compacts (H n)} (F : Y → Stage K)
    (h : ContDiff ℝ ∞ (fun p : Y × H n ↦ F p.1 p.2)) : Continuous F := by
  apply (ContDiffMapSupportedIn.continuous_iff_comp F).mpr
  intro i
  let D (p : Y × H n) := iteratedFDeriv ℝ i (F p.1) p.2
  have hd : Continuous D := (smooth_jet (F := fun x ↦ ⇑(F x)) h i).continuous
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hk := (isCompact_closedBall a 1).prod K.isCompact
  obtain ⟨δ,hδ,e⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hd.continuousOn) (ε/2) (half_pos hε)
  refine ⟨min 1 δ,lt_min one_pos hδ,fun b hb ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [BoundedContinuousFunction.dist_le (half_pos hε).le]
  intro z
  simp only [Function.comp_apply,ContDiffMapSupportedIn.structureMapCLM_top_apply]
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hb
  by_cases hz : z ∈ K
  · exact (e (x := (b,z)) ⟨mem_closedBall.mpr h₁.le,hz⟩
      (y := (a,z)) ⟨mem_closedBall_self zero_le_one,hz⟩
      (by rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]; exact h₂)).le
  have he (y : Y) : iteratedFDeriv ℝ i (F y) z = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht ↦ hz ((F y).tsupport_subset
      (tsupport_iteratedFDeriv_subset i ht))
  rw [he,he,dist_self]
  exact (half_pos hε).le

end Regularization

end ANNS.ChapterIII.LocalDolbeault
