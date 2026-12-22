module

public import ANNS.ChapterIII.WeierstrassRule
public import ANNS.ChapterIII.WeierstrassSigns

/-! # Signs on a union of open simplices and analytic tests for balls -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift
open CWBridge

variable {X ι : Type} [TopologicalSpace X] {T : Triangulation X ι} {A : Set X} {f : X → ℝ}

/-- Only continuity and propagation of zeros on the selected open simplices
are needed. The function can be arbitrary outside their union. -/
theorem relative_sign (hc : ContinuousOn f A)
    (ha : ∀ {x y}, Shared T x y → x ∈ A → y ∈ A)
    (hf : ∀ {x y}, Shared T x y → x ∈ A → f x = 0 → f y = 0)
    {x y : X} (e : Shared T x y) (hx : x ∈ A) : MatchSign (f x) (f y) := by
  have strict : ∀ {p q}, Shared T p q → p ∈ A → f p < 0 → f q < 0 := by
    rintro p q ⟨s,hp,hq⟩ hpa hn
    by_contra h
    let D := stratum T s
    let _ : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp
      (FiniteLift.stratum_preconnected (hp.mem (T.homeomorph p).property))
    have hd (z : D) : z.val ∈ A := ha (show Shared T p z.val from ⟨s,hp,z.property⟩) hpa
    have c : Continuous (fun z : D => f z.val) :=
      hc.comp_continuous continuous_subtypeVal hd
    obtain ⟨z,hz⟩ := intermediate_value_univ₂ (a := (⟨p,hp⟩ : D)) (b := (⟨q,hq⟩ : D))
      c (continuous_const (y := (0 : ℝ))) hn.le (not_lt.mp h)
    exact hn.ne (hf (show Shared T z.val p from ⟨s,z.property,hp⟩) (hd z) hz)
  have hy := ha e hx
  have hz : f x = 0 ↔ f y = 0 := ⟨hf e hx,hf e.symm hy⟩
  have hn : f x < 0 ↔ f y < 0 := ⟨strict e hx,strict e.symm hy⟩
  exact ⟨hn,by rw [le_iff_lt_or_eq,le_iff_lt_or_eq,hn,hz]⟩

/-- The two affine inequalities in each coordinate detect membership in
the open ball for the maximum norm. -/
theorem ball_rule {k : ℕ} (p : Base k) {r : ℝ} (hr : 0 < r) (x : Base k) :
    Rule x (fun y z => y ∈ Metric.ball p r ↔ z ∈ Metric.ball p r) := by
  let u (i : Fin k) (y : Base k) := -r - (y i - p i)
  let v (i : Fin k) (y : Base k) := (y i - p i) - r
  have h (i : Fin k) : AnalyticAt ℝ (fun y : Base k => y i - p i) x :=
    ((ContinuousLinearMap.proj i : Base k →L[ℝ] ℝ).analyticAt x).sub analyticAt_const
  have hu (i : Fin k) : AnalyticAt ℝ (u i) x := analyticAt_const.sub (h i)
  have hv (i : Fin k) : AnalyticAt ℝ (v i) x := (h i).sub analyticAt_const
  have hm (y : Base k) : y ∈ Metric.ball p r ↔ ∀ i, u i y < 0 ∧ v i y < 0 := by
    rw [Metric.mem_ball,dist_pi_lt_iff hr]
    refine forall_congr' fun i => ?_
    unfold u v
    rw [Real.dist_eq,abs_lt,sub_neg,sub_neg]
  have hall := Rule.all (P := fun i y z =>
    MatchSign (u i y) (u i z) ∧ MatchSign (v i y) (v i z))
    (fun i => (Rule.sign (hu i)).and (Rule.sign (hv i)))
  refine hall.imp fun y z e => ?_
  rw [hm y,hm z]
  exact forall_congr' fun i => and_congr (e i).1.1 (e i).2.1

end ANNS.ChapterIII.Triangulations.WeierstrassLift
