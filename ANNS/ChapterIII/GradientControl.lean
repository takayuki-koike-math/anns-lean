module

public import ANNS.ChapterIII.GradientExponent

/-! # ANNS III.2.57. Combining estimates with possibly different exponents near a compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Gradient

open ComplexTangent Filter Set
open scoped Topology NNReal Classical

variable {n m k : ℕ}

variable {X : Type} {v g : X → ℝ}

def Estimate (l : Filter X) (v g : X → ℝ) : Prop :=
  ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∀ᶠ x in l, v x ^ θ ≤ C * g x

theorem Estimate.transfer {Y : Type} {l : Filter X} {k : Filter Y} {a : Y → X}
    {w b : Y → ℝ} {L : ℝ} (e : Estimate l v g) (ha : Tendsto a k l)
    (hw : ∀ᶠ x in k, v (a x) = w x) (hL : 0 < L)
    (hg : ∀ᶠ x in k, g (a x) ≤ L * b x) : Estimate k w b := by
  obtain ⟨θ,hθ,C,hc,h⟩ := e
  refine ⟨θ,hθ,C * L,mul_pos hc hL,?_⟩
  filter_upwards [ha.eventually h,hw,hg] with x hx he hk
  rw [← he,mul_assoc]
  exact hx.trans (mul_le_mul_of_nonneg_left hk hc.le)

variable [TopologicalSpace X]

def Near (v g : X → ℝ) (s : Set X) : Prop :=
  ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∃ U : Set X, IsOpen U ∧ s ⊆ U ∧
    ∀ x ∈ U, v x ≤ 1 ∧ v x ^ θ ≤ C * g x

theorem enlarge {x y C K θ η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hθ : 0 < θ)
    (h : x ≤ 1 ∧ x^θ ≤ C*y) (ht : θ ≤ η) (hc : C ≤ K) :
    x ≤ 1 ∧ x^η ≤ K*y := by
  refine ⟨h.1,le_trans ?_ (h.2.trans (mul_le_mul_of_nonneg_right hc hy))⟩
  rcases hx.eq_or_lt with hz|hp
  · rw [← hz,Real.zero_rpow hθ.ne',Real.zero_rpow (hθ.trans_le ht).ne']
  exact Real.rpow_le_rpow_of_exponent_ge hp h.1 ht

theorem near_union (hv : ∀ x, 0 ≤ v x) (hg : ∀ x, 0 ≤ g x) {s t : Set X}
    (hs : Near v g s) (ht : Near v g t) : Near v g (s ∪ t) := by
  obtain ⟨θ,hθ,C,hc,U,hu,hs,ha⟩ := hs
  obtain ⟨η,hη,K,hk,V,hv',ht,hb⟩ := ht
  refine ⟨max θ η,⟨lt_max_of_lt_left hθ.1,max_lt hθ.2 hη.2⟩,max C K,
    lt_max_of_lt_left hc,U ∪ V,hu.union hv',union_subset_union hs ht,?_⟩
  rintro x (hx|hx)
  · exact enlarge (hv _) (hg _) hθ.1 (ha x hx) (le_max_left _ _) (le_max_left _ _)
  exact enlarge (hv _) (hg _) hη.1 (hb x hx) (le_max_right _ _) (le_max_right _ _)

theorem compact_control (hv : ∀ x, 0 ≤ v x) (hg : ∀ x, 0 ≤ g x)
    {s : Set X} (hs : IsCompact s) (h : ∀ x ∈ s, Estimate (𝓝 x) v g)
    (hl : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, v y ≤ 1) : Near v g s := by
  refine hs.induction_on (p := Near v g) ?_ ?_ ?_ ?_
  · exact ⟨1/2,⟨by norm_num,by norm_num⟩,1,one_pos,∅,isOpen_empty,Subset.rfl,by simp⟩
  · rintro a b hab ⟨θ,hθ,C,hc,U,hu,hb,hd⟩
    exact ⟨θ,hθ,C,hc,U,hu,hab.trans hb,hd⟩
  · exact fun _ _ ↦ near_union hv hg
  intro x hx
  obtain ⟨θ,hθ,C,hc,hg'⟩ := h x hx
  obtain ⟨U,hu,ho,he⟩ := mem_nhds_iff.mp ((hl x hx).and hg')
  exact ⟨U,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds he),
    θ,hθ,C,hc,U,ho,Subset.rfl,fun _ hu' ↦ hu hu'⟩

end ANNS.ChapterIII.Gradient
