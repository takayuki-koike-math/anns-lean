module

public import ANNS.ChapterIII.WeierstrassTrackedLinear

/-! # Vertical interpolation including collapsed intervals -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open VerticalStep

variable {D G : Type} [TopologicalSpace D] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {d : D → G} {a b t : D → ℝ}

theorem Known.mul (ha : Known d a) (hb : Known d b) : Known d (fun y => a y * b y) :=
  (ha.pair hb).map (q := fun p => p.1 * p.2)
    fun _ => ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).mul ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _)

theorem Known.min (ha : Known d a) (hb : Known d b) : Known d (fun y => min (a y) (b y)) :=
  (ha.pair hb).patch (A := fun p => Min.min p.1 p.2)
    ((Patch.analytic (fun _ => (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _)).min
      (Patch.analytic (fun _ => (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _)))

theorem Known.max (ha : Known d a) (hb : Known d b) : Known d (fun y => max (a y) (b y)) :=
  (ha.pair hb).patch (A := fun p => Max.max p.1 p.2)
    ((Patch.analytic (fun _ => (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _)).max
      (Patch.analytic (fun _ => (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _)))

theorem Known.div (ha : Known d a) (hb : Known d b) (hc : Continuous (fun y => a y / b y)) :
    Known d (fun y => a y / b y) := by
  let L (p : ℝ × ℝ) (z : ℝ) := z = p.1 / p.2
  refine (ha.pair hb).graph hc (L := L) (fun _ _ => Iff.rfl) ?_
  intro x
  let p := ((a x,b x),a x / b x)
  have hf := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).analyticAt p
  have hu := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp hf
  have hv := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp hf
  have hw := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).analyticAt p
  have hr := (Rule.sign hv).and ((Rule.sign hw).and (equal_rule (hw.mul hv) hu))
  refine hr.imp ?_
  intro y z e
  have he : y.1.2 = 0 ↔ z.1.2 = 0 := e.1.zero
  change y.2 = y.1.1 / y.1.2 ↔ z.2 = z.1.1 / z.1.2
  by_cases hy : y.1.2 = 0
  · rw [hy,he.mp hy,div_zero,div_zero]
    exact e.2.1.zero
  rw [eq_div_iff hy,eq_div_iff (mt he.mpr hy)]
  exact e.2.2

theorem Known.move (ha : Known d a) (hb : Known d b) (ht : Known d t)
    (hp : ∀ x, (a x = 0 ∧ b x = 0) ∨ (0 < a x ∧ 0 < b x)) :
    Known d (fun y => VerticalStep.move (a y) (b y) (t y)) := by
  have hc := continuous_piece ha.continuous hb.continuous ht.continuous hp
  have hu := (((ht.max (ht.const 0)).min ha).mul hb).div ha
    (by simpa only [piece,div_mul_eq_mul_div] using hc)
  simp only [VerticalStep.move,piece,div_mul_eq_mul_div]
  exact ((ht.min (ht.const 0)).add ((ht.sub ha).max (ht.const 0))).add hu

end ANNS.ChapterIII.Triangulations.WeierstrassLift
