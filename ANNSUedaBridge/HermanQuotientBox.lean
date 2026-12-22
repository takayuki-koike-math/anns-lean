module

public import ANNSUedaBridge.HermanPairDescent

/-! # ANNS III.3.11. A box near the negative axis and the correction for the second return. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r R d K C : ℝ}
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
def Suits (b x : ℝ) (k : ℕ) : Prop :=
  k ≤ 2 ∧ -x-b+k ∈ Icc (0:ℝ) 1

def predicted (b : ℝ) (k : ℕ) (w : ℂ) : ℂ := -w-b+k

theorem predicted_succ (b : ℝ) (k : ℕ) (w : ℂ) :
    predicted b (k+1) w = predicted b k w + 1 := by
  rw [predicted,predicted,Nat.cast_succ,add_assoc]

theorem Suits.inside (f : Suits b x k) (p : w ∈ box x r)
    (e : ‖ξ - predicted b k w‖ ≤ 1/1000) :
    ξ.re ∈ shortInterval ∧ |ξ.im| < r+40 := by
  have l := abs_le.mp ((abs_re_le_norm _).trans e)
  have j := abs_le.mp ((abs_im_le_norm _).trans e)
  simp only [predicted,sub_re,sub_im,add_re,add_im,neg_re,neg_im,ofReal_re,ofReal_im,
    natCast_re,natCast_im] at l j
  exact ⟨⟨by linarith [abs_lt.mp p.1,f.2.1],by linarith [abs_lt.mp p.1,f.2.2]⟩,
    abs_lt.mpr (by constructor <;> linarith [abs_lt.mp p.2])⟩

theorem predicted_bound (p : b ∈ Ioo (0:ℝ) 2) (i : x ∈ Icc (-1:ℝ) 0)
    (j : w ∈ box x r) (l : k ≤ 2) : ‖predicted b k w‖ ≤ r+7 := by
  rw [predicted]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_sub_le _ _) _).trans
  rw [norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos p.1,norm_natCast]
  have m : (k:ℝ) ≤ 2 := by exact_mod_cast l
  linarith [box_magnitude i j,p.2]
end Herman
end
end ANNS.ChapterIII.Dynamics
