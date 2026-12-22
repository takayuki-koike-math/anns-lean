module

public import ANNS.ChapterIII.WeierstrassTrackedWalls

/-! # Closed boxes with a relative sign rule -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open Metric ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

theorem closed_ball_rule {k : ℕ} (p : Base k) {r : ℝ} (hr : 0 < r) (x : Base k) :
    Rule x (fun y z => y ∈ Metric.closedBall p r ↔ z ∈ Metric.closedBall p r) := by
  let u (i : Fin k) (y : Base k) := -r - (y i - p i)
  let v (i : Fin k) (y : Base k) := (y i - p i) - r
  have h (i : Fin k) : AnalyticAt ℝ (fun y : Base k => y i - p i) x :=
    ((ContinuousLinearMap.proj i : Base k →L[ℝ] ℝ).analyticAt x).sub analyticAt_const
  have hu (i : Fin k) : AnalyticAt ℝ (u i) x := analyticAt_const.sub (h i)
  have hv (i : Fin k) : AnalyticAt ℝ (v i) x := (h i).sub analyticAt_const
  have hm (y : Base k) : y ∈ Metric.closedBall p r ↔ ∀ i, u i y ≤ 0 ∧ v i y ≤ 0 := by
    rw [Metric.mem_closedBall,dist_pi_le_iff hr.le]
    refine forall_congr' fun i => ?_
    unfold u v
    rw [Real.dist_eq,abs_le,sub_nonpos,sub_nonpos]
  have hall := Rule.all (P := fun i y z =>
    MatchSign (u i y) (u i z) ∧ MatchSign (v i y) (v i z))
    (fun i => (Rule.sign (hu i)).and (Rule.sign (hv i)))
  refine hall.imp fun y z e => ?_
  rw [hm y,hm z]
  exact forall_congr' fun i => and_congr (e i).1.2 (e i).2.2


variable {k : ℕ} {x : Space k} {R : Space k → Space k → Prop}
    {D : Set (Space k)} {ι : Type} {T : Triangulation D ι}

structure ClosedBox (R : Space k → Space k → Prop) where
  p : Space k
  r : ℝ
  hr : 0 < r
  J : Type
  finite : Finite J
  F : J → Space k → ℝ
  W : J → Wall k
  cont : ∀ j, ContinuousOn (F j) (closedBall p r)
  keep : ∀ j y, y ∈ closedBall p r → ∀ z ∈ closedBall p r,
    ((W j).hit y → (W j).hit z) → F j y = 0 → F j z = 0
  rule : ∀ y ∈ closedBall p r, ∀ z ∈ closedBall p r, (∀ j, MatchSign (F j y) (F j z)) → R y z

theorem VerticalRule.closed_box (h : VerticalRule x R) : ∃ B : ClosedBox R, x ∈ ball B.p B.r := by
  obtain ⟨J,t,g,D,hg,hd,he⟩ := h
  choose W hw using fun j => (hg j).wall
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hd (eventually_all.mpr hw))
  refine ⟨⟨x,r,hr,J,t,g,W,fun j y hy => ((hb hy).2 j).1.continuousWithinAt,
    ?_,fun _ hy _ hz => he _ (hb hy).1 _ (hb hz).1⟩,mem_ball_self hr⟩
  intro j y hy z hz hq h0
  exact ((hb hz).2 j).2.mpr ((((hb hy).2 j).2.mp h0).imp_right hq)


theorem ClosedBox.controls (B : ClosedBox R)
    (h : ∀ {x y : D}, Shared T x y →
      (x.val.1 ∈ closedBall B.p.1 B.r ↔ y.val.1 ∈ closedBall B.p.1 B.r) ∧
      (∀ j, (B.W j).hit x.val → (B.W j).hit y.val) ∧
      ((flatWall k (B.p.2-B.r)).hit x.val → (flatWall k (B.p.2-B.r)).hit y.val) ∧
      ((flatWall k (B.p.2+B.r)).hit x.val → (flatWall k (B.p.2+B.r)).hit y.val)) :
    ∀ {x y : D}, Shared T x y → x.val ∈ closedBall B.p B.r → y.val ∈ closedBall B.p B.r ∧ R x.val y.val := by
  let A := (Subtype.val : D → Space k) ⁻¹' closedBall B.p B.r
  have hs (c : ℝ) (hh : ∀ {x y : D}, Shared T x y →
      (flatWall k c).hit x.val → (flatWall k c).hit y.val) {x y : D} (e : Shared T x y) :
      MatchSign (x.val.2-c) (y.val.2-c) := by
    let f (z : D) := z.val.2 - c
    have hc : Continuous f := (continuous_snd.comp continuous_subtypeVal).sub continuous_const
    have ho : OnFaces T {z | f z = 0} :=
      ⟨isClosed_eq hc continuous_const,fun hx hv => (hit_level _ _).mp
        (hh hx ((hit_level _ _).mpr hv))⟩
    exact sign_on_faces hc ho e
  have ha : ∀ {x y : D}, Shared T x y → x ∈ A → y ∈ A := by
    intro x y e hx
    have hl := hs (B.p.2-B.r) (fun e' => (h e').2.2.1) e
    have hu := hs (B.p.2+B.r) (fun e' => (h e').2.2.2) e
    change x.val ∈ closedBall B.p B.r at hx
    change y.val ∈ closedBall B.p B.r
    rw [mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,abs_le] at hx ⊢
    refine ⟨(h e).1.mp hx.1,?_,?_⟩
    · have ht : ¬ y.val.2 - (B.p.2-B.r) < 0 := fun hle =>
        (show ¬ x.val.2 - (B.p.2-B.r) < 0 by linarith [hx.2.1]) (hl.1.mpr hle)
      linarith
    have ht := hu.2.mp (by linarith [hx.2.2])
    linarith
  intro x y e hx
  refine ⟨ha e hx,?_⟩
  apply B.rule _ hx _ (ha e hx)
  intro j
  have hc : ContinuousOn (fun z : D => B.F j z.val) A :=
    (B.cont j).comp continuous_subtypeVal.continuousOn fun _ h' => h'
  exact relative_sign (T := T) hc ha (fun {u v} e' hu =>
    B.keep j u.val hu v.val (ha e' hu) ((h e').2.1 j)) e hx

end ANNS.ChapterIII.Triangulations.WeierstrassLift
