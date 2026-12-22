module

public import ANNSUedaBridge.HermanReserveLow

/-! # ANNS III.3.11. Uniform room in the exponential regime. -/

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
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
variable {α β ε H : ℝ} {z : ℂ}

theorem LowWidth.window (a : LowWidth α C r s) (v : 0 < β) (l : β < 1) :
    WindowBound C α r (padded β s+100) (r/2) := by
  have z := zero_le_one.trans a.lower.2
  have y : 0 ≤ r := by linarith [a.lower.1]
  have g : 1+r ≤ Real.exp (r/2) := by
    calc
      1+r ≤ (r/4+1)^2 := by nlinarith [a.lower.1]
      _ ≤ Real.exp (r/4)^2 :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = _ := by rw [sq,← Real.exp_add]; congr 1;ring
  have x : s ≤ Real.exp (r/2) := by
    rw [a.next]
    exact Real.exp_le_exp.mpr (by linarith [a.price])
  have b : padded β s + 100 ≤ 117*s := by linarith [a.lower.2,(padded_bounds v l z).2]
  refine ⟨by positivity,by linarith [(padded_bounds v l z).1],?_,?_,?_⟩
  · linarith only [(padded_bounds a.pos a.small y).2,g]
  · linarith only [x,b,z]
  have o : 0 ≤ α*s := mul_nonneg a.pos.le z
  linarith only [a.small_scale,a.large,y,o,(padded_bounds a.pos a.small y).1,
    mul_le_mul_of_nonneg_left b a.pos.le]

theorem reserved_windows (h : Irrational α) (p : 0 < α) (l : α < 1)
    (c : 256 ≤ C) (u : 4*C ≤ r) :
    ∃ s D : ℝ, 1 ≤ s ∧ Growth C (Real.log α⁻¹) r s ∧
      WindowBound C α r (padded (Int.fract α⁻¹) s+100) D := by
  have v : 0 < Int.fract α⁻¹ := lt_of_le_of_ne (Int.fract_nonneg _) fun t =>
    (h.inv.ne_int ⌊α⁻¹⌋) (sub_eq_zero.mp t.symm)
  rcases le_total (Real.log α⁻¹+C) r with b|b
  · have a : HighWidth α C r (α⁻¹ * (r - Real.log α⁻¹ - C + 1)) :=
      ⟨p,l,by linarith,b,rfl⟩
    exact ⟨_,_,a.lower.2,a.growth,a.window (digit_pair p l) v (Int.fract_lt_one _)⟩
  have a : LowWidth α C r (Real.exp (r/C)) := ⟨p,l,c,u,b,rfl⟩
  exact ⟨_,_,a.lower.2,a.growth,a.window v (Int.fract_lt_one _)⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
