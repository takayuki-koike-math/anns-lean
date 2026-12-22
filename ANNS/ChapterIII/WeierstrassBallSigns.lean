module

public import ANNS.ChapterIII.WeierstrassBallBasis

/-! # Simultaneous analytic inequalities for a coordinate ball and its closure

The norm on the model space is the maximum of the coordinate norms.
Each coordinate contributes one test, with the same function for the
strict and weak inequalities.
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

theorem CoordinateBall.tests (h : CoordinateBall C U) (ha : RealAtlas C n) (x : X) :
    ∃ (I : Type) (_ : Finite I) (F : I → H (C x).dim → ℝ),
      (∀ i, AnalyticAt ℝ (F i) ((C x).e x)) ∧
      ∀ᶠ y in 𝓝 x, (y ∈ U ↔ ∀ i, F i ((C x).e y) < 0) ∧
        (y ∈ closure U ↔ ∀ i, F i ((C x).e y) ≤ 0) := by
  by_cases hx : x ∈ closure U
  · obtain ⟨p,r,hr,hs,ho,hc⟩ := h
    let f := Chart.coord (C x) (C p) id
    let g (i : Fin (C p).dim) (z : H (C x).dim) := f z i - (C p).e p i
    let F (i : Fin (C p).dim) (z : H (C x).dim) := Complex.normSq (g i z) - r^2
    have hf : AnalyticAt ℝ f ((C x).e x) := ha.2.2 x p x (ha.2.1 x) (hs hx)
    refine ⟨Fin (C p).dim,inferInstance,F,?_,?_⟩
    · intro i
      have hi : AnalyticAt ℝ (fun z => f z i) ((C x).e x) :=
        (analyticAt_pi_iff (f := fun j z => f z j)).mp hf i
      have hg : AnalyticAt ℝ (g i) ((C x).e x) := hi.sub analyticAt_const
      have hre := (Complex.reCLM.analyticAt _).comp hg
      have him := (Complex.imCLM.analyticAt _).comp hg
      have hsq : AnalyticAt ℝ (fun z => Complex.normSq (g i z)) ((C x).e x) :=
        (hre.mul hre).add (him.mul him)
      exact hsq.sub analyticAt_const
    filter_upwards [(C x).e.open_source.mem_nhds (ha.2.1 x),
      (C p).e.open_source.mem_nhds (hs hx)] with y hy hp
    have he : f ((C x).e y) = (C p).e y :=
      Chart.coord_at (a := C x) (b := C p) (F := id) hy
    constructor
    · rw [ho y hp,Metric.mem_ball,dist_pi_lt_iff hr]
      refine forall_congr' fun i => ?_
      unfold F g
      rw [he,sub_neg,Complex.normSq_eq_norm_sq,sq_lt_sq₀ (norm_nonneg _) hr.le,
        dist_eq_norm]
    rw [hc y hp,Metric.mem_closedBall,dist_pi_le_iff hr.le]
    refine forall_congr' fun i => ?_
    unfold F g
    rw [he,sub_nonpos,Complex.normSq_eq_norm_sq,sq_le_sq₀ (norm_nonneg _) hr.le,
      dist_eq_norm]
  refine ⟨Unit,inferInstance,fun _ _ => 1,fun _ => analyticAt_const,?_⟩
  have hn : (closure U)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
  filter_upwards [hn] with y hy
  have hU : y ∉ U := fun h' => hy (subset_closure h')
  exact ⟨⟨fun h' => (hU h').elim,fun ht => (not_lt_of_ge zero_le_one (ht ())).elim⟩,
    ⟨fun h' => (hy h').elim,fun ht => (not_le_of_gt zero_lt_one (ht ())).elim⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
