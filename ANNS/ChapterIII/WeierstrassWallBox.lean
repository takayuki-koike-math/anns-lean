module

public import ANNS.ChapterIII.WeierstrassWalls
public import ANNS.ChapterIII.WeierstrassGate
public import ANNS.ChapterIII.WeierstrassRegularRules

/-! # Representing every local sign rule by a box with finitely many monic walls -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open Metric

variable {k : ℕ} {x : Space k} {R : Space k → Space k → Prop}

theorem VerticalAt.wall {f : Space k → ℝ} (hf : VerticalAt f x) :
    ∃ w : Wall k, ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
      (f y = 0 ↔ ((∀ᶠ z in 𝓝 x, f z = 0) ∨ w.hit y)) := by
  have hc : ∀ᶠ y in 𝓝 x, ContinuousAt f y :=
    hf.1.eventually_analyticAt.mono fun _ h => h.continuousAt
  by_cases h : ∀ᶠ z in 𝓝 x, f z = 0
  · exact ⟨flatWall k 0,(hc.and h).mono fun _ he => ⟨he.1,iff_of_true he.2 (Or.inl h)⟩⟩
  let F := fun z : Space k => f (x + z)
  have ha : AnalyticAt ℝ F 0 :=
    hf.1.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero x)
  obtain ⟨n,a,_,U,W,hf',_⟩ := real_window (f := F) (g := fun _ : Empty => F)
    ha (hf.2.resolve_left h) (fun _ => ha) univ_mem
  let a' := fun y : Base k => a (y - x.1)
  have ha' (j : Fin n) : AnalyticAt ℝ (fun y => a' y j) x.1 :=
    (hf'.coeff j _ hf'.center).comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self x.1)
  obtain ⟨P,hm,hp,he⟩ := gate ha' x.2
  have hq : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    have ht : Tendsto (fun y => y - x) (𝓝 x) (𝓝 (x - x)) :=
      (continuous_id.sub continuous_const : Continuous (fun y => y - x)).tendsto x
    rwa [sub_self] at ht
  have ht : Tendsto Prod.fst (𝓝 x) (𝓝 x.1) := continuous_fst.continuousAt
  refine ⟨⟨P,2*n,hm,hp⟩,?_⟩
  filter_upwards [hc,ht.eventually he,hq
    ((hf'.base.prod hf'.interval).mem_nhds (show (0 : Space k) ∈ U ×ˢ W from
      ⟨hf'.center,hf'.zero⟩))] with y hy he' hz
  refine ⟨hy,?_⟩
  rw [or_iff_right h]
  have hu := hf'.main (y-x) hz
  have ee : F (y-x) = f y := congrArg f (by abel)
  rw [ee] at hu
  exact hu.trans (he' y.2).symm

structure WallBox (R : Space k → Space k → Prop) where
  p : Space k
  r : ℝ
  hr : 0 < r
  J : Type
  finite : Finite J
  F : J → Space k → ℝ
  W : J → Wall k
  cont : ∀ j, ContinuousOn (F j) (ball p r)
  keep : ∀ j y, y ∈ ball p r → ∀ z ∈ ball p r,
    ((W j).hit y → (W j).hit z) → F j y = 0 → F j z = 0
  rule : ∀ y ∈ ball p r, ∀ z ∈ ball p r, (∀ j, MatchSign (F j y) (F j z)) → R y z

theorem VerticalRule.box (h : VerticalRule x R) : ∃ B : WallBox R, x ∈ ball B.p B.r := by
  obtain ⟨J,t,g,D,hg,hd,he⟩ := h
  choose W hw using fun j => (hg j).wall
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hd (eventually_all.mpr hw))
  refine ⟨⟨x,r,hr,J,t,g,W,fun j y hy => ((hb hy).2 j).1.continuousWithinAt,
    ?_,fun _ hy _ hz => he _ (hb hy).1 _ (hb hz).1⟩,mem_ball_self hr⟩
  intro j y hy z hz hq h0
  exact ((hb hz).2 j).2.mpr ((((hb hy).2 j).2.mp h0).imp_right hq)

end ANNS.ChapterIII.Triangulations.WeierstrassLift
