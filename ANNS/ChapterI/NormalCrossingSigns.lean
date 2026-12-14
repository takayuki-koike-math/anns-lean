module

public import ANNS.ChapterI.CoorientedSides
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Signs detected by a transverse arc at a common zero -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.Hypersurface

def half : Bool → Set ℝ
  | true => Ioi 0
  | false => Iio 0

theorem half_open (b : Bool) : IsOpen (half b) := by
  cases b
  · exact isOpen_Iio
  · exact isOpen_Ioi

theorem half_sign {b : Bool} {z : ℝ} :
    z ∈ half b ↔ z ≠ 0 ∧ decide (0<z)=b := by
  cases b
  · change z<0 ↔ _
    simp only [decide_eq_false_iff_not,not_lt]
    exact ⟨fun h ↦ ⟨h.ne,h.le⟩,fun h ↦ lt_of_le_of_ne h.2 h.1⟩
  · change 0<z ↔ _
    simp only [decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨h.ne',h⟩,And.right⟩

theorem same_half {X : Type*} [TopologicalSpace X] {S : Set X} (hs : IsPreconnected S)
    {f : X → ℝ} (hf : ContinuousOn f S) (hn : ∀ x ∈ S, f x ≠ 0)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) {b : Bool} (hb : f x ∈ half b) : f y ∈ half b := by
  cases b
  · change f x < 0 at hb
    change f y < 0
    by_contra! h
    obtain ⟨z,hz,he⟩ := hs.intermediate_value hx hy hf (show 0 ∈ Icc (f x) (f y) from ⟨hb.le,h⟩)
    exact hn z hz he
  · change 0 < f x at hb
    change 0 < f y
    by_contra! h
    obtain ⟨z,hz,he⟩ := hs.intermediate_value hy hx hf (show 0 ∈ Icc (f y) (f x) from ⟨h,hb.le⟩)
    exact hn z hz he

theorem stays_in_half {u : ℝ → ℝ} {a : ℝ} (h₀ : u 0=0)
    (hd : HasDerivAt u a 0) (ha : 0<a) (b : Bool) :
    ∀ᶠ t in 𝓝[half b] 0, u t ∈ half b := by
  cases b
  · filter_upwards [hd.tendsto_slope_zero_left.eventually (isOpen_Ioi.mem_nhds ha),self_mem_nhdsWithin]
      with t ht ht'
    change 0 < t⁻¹ • (u (0+t)-u 0) at ht
    rw [zero_add,h₀,sub_zero,smul_eq_mul] at ht
    have hn : t⁻¹<0 := inv_lt_zero.mpr ht'
    exact neg_of_mul_pos_right ht hn.le
  · filter_upwards [hd.tendsto_slope_zero_right.eventually (isOpen_Ioi.mem_nhds ha),self_mem_nhdsWithin]
      with t ht ht'
    change 0 < t⁻¹ • (u (0+t)-u 0) at ht
    rw [zero_add,h₀,sub_zero,smul_eq_mul] at ht
    have hn : 0<t⁻¹ := inv_pos.mpr ht'
    exact pos_of_mul_pos_right ht hn.le

theorem common_sign {X : Type*} [TopologicalSpace X] {x : X} (γ : ℝ → X)
    (hγ : Tendsto γ (𝓝 0) (𝓝 x)) (h₀ : γ 0=x) {f g : X → ℝ} (hf : f x=0) (hg : g x=0)
    {a c : ℝ} (df : HasDerivAt (f ∘ γ) a 0) (dg : HasDerivAt (g ∘ γ) c 0)
    (ha : 0<a) (hc : 0<c) (b : Bool) (s : Set X) (hs : s ∈ 𝓝 x) :
    ∃ z ∈ s, f z ∈ half b ∧ g z ∈ half b := by
  have hne : NeBot (𝓝[half b] 0) := by cases b <;> unfold half <;> infer_instance
  have h := (hγ.mono_left (nhdsWithin_le_nhds (s := half b))).eventually (show ∀ᶠ z in 𝓝 x, z ∈ s from hs)
  obtain ⟨t,ht,htf,htg⟩ := (h.and ((stays_in_half (by simp [h₀,hf]) df ha b).and
    (stays_in_half (by simp [h₀,hg]) dg hc b))).exists
  exact ⟨γ t,ht,htf,htg⟩

end ANNS.Hypersurface
