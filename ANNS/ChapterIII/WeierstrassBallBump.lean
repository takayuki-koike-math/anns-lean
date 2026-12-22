module

public import ANNS.ChapterIII.WeierstrassBallSigns

/-! # ANNS III.2.55. An analytic defining function for a coordinate ball

The coordinate factors are positive in the open ball. On its frontier
at least one factor vanishes. We retain the chart formula on all of the
space and assert regularity only at points in the closure.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Filter Topology
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Underlying ComplexTangent

variable {X : Type} [TopologicalSpace X] {C : X → Chart X} {n : ℕ} {U : Set X}

theorem CoordinateBall.bump (h : CoordinateBall C U) (ha : RealAtlas C n) (ho : IsOpen U) :
    ∃ (p : X) (b : X → ℝ), closure U ⊆ (C p).e.source ∧
      (∀ y ∈ U, b y ≠ 0) ∧ (∀ y ∈ closure U, y ∉ U → b y = 0) ∧
      (∀ x ∈ closure U, ContinuousAt b x) ∧
      (∀ x ∈ closure U, AnalyticAt ℝ (b ∘ (C x).e.symm) ((C x).e x)) := by
  obtain ⟨p,r,hr,hs,hU,hK⟩ := h
  let D (i : Fin (C p).dim) (z : H (C p).dim) := z i - (C p).e p i
  let F (i : Fin (C p).dim) (z : H (C p).dim) := r^2 - Complex.normSq (D i z)
  let P := ∏ i, F i
  let b : X → ℝ := P ∘ (C p).e
  have hP (z : H (C p).dim) : AnalyticAt ℝ P z := by
    refine Finset.analyticAt_prod Finset.univ (f := F) fun i _ => ?_
    have hd : AnalyticAt ℝ (D i) z :=
      ((ContinuousLinearMap.proj i : H (C p).dim →L[ℝ] ℂ).analyticAt z).sub analyticAt_const
    have hre := (Complex.reCLM.analyticAt _).comp hd
    have him := (Complex.imCLM.analyticAt _).comp hd
    have hsq : AnalyticAt ℝ (fun w => Complex.normSq (D i w)) z :=
      (hre.mul hre).add (him.mul him)
    exact analyticAt_const.sub hsq
  have edge (y : X) (hy : y ∈ frontier U) : b y = 0 := by
    rw [frontier,ho.interior_eq] at hy
    have hle := (hK y (hs hy.1)).mp hy.1
    have hn := mt (hU y (hs hy.1)).mpr hy.2
    rw [Metric.mem_closedBall,dist_pi_le_iff hr.le] at hle
    rw [Metric.mem_ball,dist_pi_lt_iff hr] at hn
    obtain ⟨i,hi⟩ := not_forall.mp hn
    have hd := le_antisymm (hle i) (le_of_not_gt hi)
    rw [dist_eq_norm] at hd
    simp only [b,Function.comp_apply,P,Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [F,D,Complex.normSq_eq_norm_sq,hd,sub_self]
  refine ⟨p,b,hs,?_,fun y hy hn => edge y ⟨hy,fun h => hn (interior_subset h)⟩,?_,?_⟩
  · intro y hy
    have hl := (hU y (hs (subset_closure hy))).mp hy
    rw [Metric.mem_ball,dist_pi_lt_iff hr] at hl
    simp only [b,Function.comp_apply,P,Finset.prod_apply]
    apply ne_of_gt
    apply Finset.prod_pos
    intro i _
    unfold F D
    rw [sub_pos,Complex.normSq_eq_norm_sq,sq_lt_sq₀ (norm_nonneg _) hr.le,← dist_eq_norm]
    exact hl i
  · intro x hx
    exact (hP _).continuousAt.comp ((C p).e.continuousAt (hs hx))
  intro x hx
  have hc : AnalyticAt ℝ (Chart.coord (C x) (C p) id) ((C x).e x) :=
    ha.2.2 x p x (ha.2.1 x) (hs hx)
  exact (hP _).comp hc

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
