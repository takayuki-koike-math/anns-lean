module

public import ANNSUeda.ChapterV.Uniform

/-! # ANNS V.4.4–6. Growth at a real exponent and independence of the radial scale. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}


/-- A scale need only be positive off the center and converge to zero
uniformly along it. -/
def Scale (Z : Set X) (r : X → ℝ) : Prop := Tendsto r (punctured Z) (𝓝[>] 0)

def power (r : X → ℝ) (a : ℝ) (x : X) := r x ^ (-a)

theorem Scale.pos (h : Scale Z r) : ∀ᶠ x in punctured Z,0 < r x :=
  (tendsto_nhdsWithin_iff.mp h).2

theorem Scale.diverges (h : Scale Z r) (ha : 0 < a) : Diverges Z (power r a) :=
  (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos ha)).comp h

theorem Scale.compare (h : Scale Z r) (hs : Comparable Z s r) : Scale Z s := by
  have hp := hs.positive h.pos
  obtain ⟨K,hK,hb⟩ := hs
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,hp⟩
  have hz := (tendsto_nhdsWithin_iff.mp h).1
  have hu : Tendsto (fun x => K * r x) (punctured Z) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul hz
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hp.mono fun _ hx => hx.le) (hb.mono fun _ hx => hx.2.2.1)

omit [TopologicalSpace X] in
theorem ComparableAt.power {l : Filter X} (h : ComparableAt l r s)
    (hs : ∀ᶠ x in l,0 < s x) (ha : 0 ≤ a) :
    ComparableAt l (power r a) (power s a) := by
  have hr := h.positive hs
  obtain ⟨K,hK,hb⟩ := h
  refine ⟨K ^ a,Real.rpow_pos_of_pos hK _,?_⟩
  filter_upwards [hb,hr,hs] with x hx hx' hx''
  unfold ChapterV.power
  rw [Real.rpow_neg hx'.le,Real.rpow_neg hx''.le]
  have hp := Real.rpow_pos_of_pos hx' a
  have hq := Real.rpow_pos_of_pos hx'' a
  refine ⟨(inv_pos.mpr hp).le,(inv_pos.mpr hq).le,?_,?_⟩
  · rw [← div_eq_mul_inv,le_div_iff₀ hq,inv_mul_le_iff₀ hp,mul_comm,
      ← Real.mul_rpow hK.le hx'.le]
    exact Real.rpow_le_rpow hx''.le hx.2.2.2 ha
  rw [← div_eq_mul_inv,le_div_iff₀ hp,inv_mul_le_iff₀ hq,mul_comm,
    ← Real.mul_rpow hK.le hx''.le]
  exact Real.rpow_le_rpow hx'.le hx.2.2.1 ha

theorem Scale.slower_iff (h : Scale Z r) (a : ℝ) :
    Slower Z u (power r a) ↔ Tendsto (fun x => u x * r x ^ a) (punctured Z) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro hu ε he
    filter_upwards [h.pos,hu _ (half_pos he)] with x hx hh
    have hp := Real.rpow_pos_of_pos hx a
    rw [power,Real.rpow_neg hx.le,← div_eq_mul_inv,le_div_iff₀ hp] at hh
    simpa only [dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_pos hp] using
      (show |u x * r x ^ a| < ε by
        rw [abs_mul,abs_of_pos hp]; exact hh.trans_lt (half_lt_self he))
  intro hu ε he
  filter_upwards [h.pos,hu ε he] with x hx hh
  have hp := Real.rpow_pos_of_pos hx a
  rw [power,Real.rpow_neg hx.le,← div_eq_mul_inv,le_div_iff₀ hp]
  rw [dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_pos hp] at hh
  exact hh.le

theorem Scale.slower (h : Scale Z r) (hab : a < b) : Slower Z (power r a) (power r b) := by
  rw [h.slower_iff]
  have hh := (tendsto_nhdsWithin_iff.mp h).1.rpow_const
    (Or.inr (sub_nonneg.mpr hab.le) : (0 : ℝ) ≠ 0 ∨ 0 ≤ b-a)
  rw [Real.zero_rpow (sub_pos.mpr hab).ne'] at hh
  apply hh.congr'
  filter_upwards [h.pos] with x hx
  rw [power,← Real.rpow_add hx,sub_eq_add_neg,add_comm]

end
end ANNS.ChapterV
