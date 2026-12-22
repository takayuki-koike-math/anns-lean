module

public import ANNSUedaBridge.HermanCrossingLocal

/-! # ANNS III.3.11. Translated boxes around an arbitrary real center. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open CircleKAM CircleDeg1Lift
variable {V W : CircleDeg1Liftˣ} {b c : ℝ → ℝ} {x y t α r : ℝ} {m n : ℤ} {k : ℕ}
open Complex
variable {F G B : ℂ → ℂ} {z w : ℂ} {ε : ℝ} {A : ℝ ≃o ℝ}
variable {u : ℝ}

def shiftBox (G : ℂ → ℂ) (n : ℤ) (z : ℂ) := G (z-n)+n

theorem box_sub (p : z ∈ box x r) (n : ℤ) : z-n ∈ box (x-n) r := by
  simp only [box,mem_ofPred_eq,sub_re,intCast_re,sub_sub_sub_cancel_right,sub_im,
    intCast_im,sub_zero]
  exact p

theorem BoxChart.shift (a : BoxChart W u (x-n) r G) :
    BoxChart W u x r (shiftBox G n) := by
  constructor
  · intro z p
    exact ((a.hol _ (box_sub p n)).comp (f:=fun z : ℂ => z-n)
      (analyticAt_id.sub analyticAt_const)).add analyticAt_const
  · intro z p
    rw [shiftBox,show (z+(u:ℂ)) = z-n+u+n by ring,add_sub_add_right_eq_sub]
    exact a.near _ (box_sub p n)
  intro y p
  have b : ((y-n:ℝ):ℂ) ∈ box (x-n) r := by
    rw [ofReal_sub,ofReal_intCast]
    exact box_sub p n
  rw [shiftBox,← ofReal_intCast,← ofReal_sub,a.axis _ b,map_sub_int,
    ofReal_sub,sub_add_cancel]

theorem Compatible.boxes (c : Compatible V B A) (a : PeriodChart V F B r)
    (s : 1 ≤ r) (q : Quiet V F α ε (r+100)) (e : ε ≤ 1/100000) (x : ℝ) :
    ∃ G, BoxChart (c.normal.forward α) (overhang V α) x r G := by
  have h : x - ⌈x⌉ ∈ Icc (-1:ℝ) 0 := ⟨by linarith [Int.ceil_lt_add_one x],
    sub_nonpos.mpr (Int.le_ceil x)⟩
  obtain ⟨k,t⟩ := q.fits (by linarith) h
  exact ⟨_,(c.chart a s q e h t).shift⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
