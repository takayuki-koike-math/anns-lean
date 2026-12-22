module

public import ANNSUedaBridge.HermanCrossingBox

/-! # ANNS III.3.11. A correction of at most two periods suffices in any box. -/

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

def Fits (V : CircleDeg1Liftˣ) (α x : ℝ) (k : ℕ) : Prop :=
  k ≤ 2 ∧ -x-overhang V α + k ∈ Icc (0:ℝ) 1

theorem correction_exists {u : ℝ} (h : x ∈ Icc (-1:ℝ) 0) (p : u ∈ Ioo (0:ℝ) 2) :
    ∃ k : ℕ, k ≤ 2 ∧ -x-u+k ∈ Icc (0:ℝ) 1 := by
  rcases le_total 0 (-x-u) with l|l
  · exact ⟨0,by decide,by push_cast; constructor <;> linarith [h.1,p.1]⟩
  rcases le_total (-1) (-x-u) with j|j
  · exact ⟨1,by decide,by push_cast; constructor <;> linarith⟩
  exact ⟨2,by decide,by push_cast; constructor <;> linarith [h.2,p.2]⟩

theorem Quiet.fits (q : Quiet V F α ε (r+100)) (e : ε ≤ 1/4)
    (h : x ∈ Icc (-1:ℝ) 0) : ∃ k : ℕ, Fits V α x k :=
  correction_exists h (q.overhang_bounds e)

def offset (V : CircleDeg1Liftˣ) (α : ℝ) (k : ℕ) (z : ℂ) :=
  -z - (overhang V α:ℂ) + k

theorem Fits.inside (f : Fits V α x k) (p : z ∈ box x r)
    (e : ‖w - offset V α k z‖ ≤ 1/1000) :
    w.re ∈ shortInterval ∧ |w.im| < r+40 := by
  have a := abs_le.mp ((abs_re_le_norm _).trans e)
  have b := abs_le.mp ((abs_im_le_norm _).trans e)
  simp only [offset,sub_re,sub_im,add_re,add_im,neg_re,neg_im,ofReal_re,ofReal_im,
    natCast_re,natCast_im] at a b
  exact ⟨⟨by linarith [abs_lt.mp p.1,f.2.1],by linarith [abs_lt.mp p.1,f.2.2]⟩,
    abs_lt.mpr (by constructor <;> linarith [abs_lt.mp p.2])⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
