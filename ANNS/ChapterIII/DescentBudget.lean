module

public import ANNS.ChapterIII.DescentRetraction

/-! # The concave power controlling displacement -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff NNReal
namespace ANNS.ChapterIII.Descent

theorem concave_power {θ a b : ℝ} (ht : θ ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (hb : a ≤ b) :
    (1-θ)*(b-a) ≤ b^θ * (b^(1-θ)-a^(1-θ)) := by
  rcases eq_or_lt_of_le hb with rfl|h
  · simp
  have hθ := sub_pos.mpr ht.2
  obtain ⟨z,hz,hf⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t^(1-θ))
    (fun t : ℝ => (1-θ) * t^((1-θ)-1)) h (Real.continuous_rpow_const hθ.le).continuousOn
    (fun t hh => Real.hasDerivAt_rpow_const (Or.inl (ha.trans_lt hh.1).ne'))
  have hz' : 0 < z := ha.trans_lt hz.1
  have ht' : 1 ≤ b^θ * z^((1-θ)-1) := by
    calc
      1 = z^θ * z^((1-θ)-1) := by rw [← Real.rpow_add hz'];ring_nf; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hz'.le hz.2.le ht.1.le)
        (Real.rpow_nonneg hz'.le _)
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp hf]
  calc
    _ ≤ (1-θ)*(b-a)*(b^θ * z^((1-θ)-1)) := le_mul_of_one_le_right
      (mul_nonneg hθ.le (sub_nonneg.mpr hb)) ht'
    _ = _ := by ring

def budget (θ C v : ℝ) := 2*C/(1-θ)*v^(1-θ)

theorem travel {θ C a b d g : ℝ} (ht : θ ∈ Ioo (0 : ℝ) 1) (hc : 0 < C)
    (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (h : b^θ ≤ C*g) (h' : d*g ≤ 2*(b-a)) :
    d + budget θ C a ≤ budget θ C b := by
  have hθ := sub_pos.mpr ht.2
  have hab : a ≤ b := by linarith [mul_nonneg hd hg]
  have hi : d * (b^θ * (1-θ)) ≤ 2*C*(b^θ * (b^(1-θ) - a^(1-θ))) := by
    calc
      _ ≤ d * (C*g * (1-θ)) := by gcongr
      _ = C*(1-θ)*(d*g) := by ring
      _ ≤ C*(1-θ)*(2*(b-a)) := by gcongr
      _ = 2*C*((1-θ)*(b-a)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (concave_power ht ha hab) (by positivity)
  have he : d*(1-θ) ≤ 2*C*(b^(1-θ)-a^(1-θ)) := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hb θ)
    linarith
  unfold budget
  field_simp
  linarith

end ANNS.ChapterIII.Descent
