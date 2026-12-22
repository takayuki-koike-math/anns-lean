module

public import ANNSUeda.ChapterV.End

/-! # ANNS V.4.1. Comparisons and little-o growth. -/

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


/-- Two-sided comparison of nonnegative functions, written with the
upper estimate in each direction. -/
def ComparableAt (l : Filter X) (u v : X → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in l, 0 ≤ u x ∧ 0 ≤ v x ∧ u x ≤ K * v x ∧ v x ≤ K * u x

abbrev Comparable (Z : Set X) (u v : X → ℝ) : Prop := ComparableAt (punctured Z) u v

namespace ComparableAt
omit [TopologicalSpace X]
variable {l l' : Filter X}

theorem of_bounds {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (h : ∀ᶠ x in l,0 ≤ v x ∧ K * v x ≤ u x ∧ u x ≤ L * v x) : ComparableAt l u v := by
  refine ⟨max K⁻¹ L,lt_max_of_lt_right hL,?_⟩
  filter_upwards [h] with x hx
  have hu := (mul_nonneg hK.le hx.1).trans hx.2.1
  refine ⟨hu,hx.1,hx.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.1),?_⟩
  exact (le_inv_mul_iff₀ hK).mpr hx.2.1 |>.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hu)

theorem bounds (h : ComparableAt l u v) :
    ∃ K L : ℝ,0 < K ∧ 0 < L ∧ ∀ᶠ x in l,0 ≤ v x ∧ K * v x ≤ u x ∧ u x ≤ L * v x := by
  obtain ⟨K,hK,hh⟩ := h
  exact ⟨K⁻¹,K,inv_pos.mpr hK,hK,hh.mono
    fun _ hx => ⟨hx.2.1,(inv_mul_le_iff₀ hK).mpr hx.2.2.2,hx.2.2.1⟩⟩

theorem mono (h : ComparableAt l u v) (hle : l' ≤ l) : ComparableAt l' u v := by
  obtain ⟨K,hK,hh⟩ := h
  exact ⟨K,hK,hh.filter_mono hle⟩

theorem symm (h : ComparableAt l u v) : ComparableAt l v u := by
  obtain ⟨K,hK,hh⟩ := h
  exact ⟨K,hK,hh.mono fun x hx => ⟨hx.2.1,hx.1,hx.2.2.2,hx.2.2.1⟩⟩

theorem trans (h : ComparableAt l u v) (k : ComparableAt l v ψ) : ComparableAt l u ψ := by
  obtain ⟨K,hK,hh⟩ := h
  obtain ⟨L,hL,hk⟩ := k
  refine ⟨K*L,mul_pos hK hL,?_⟩
  filter_upwards [hh,hk] with x hx hy
  refine ⟨hx.1,hy.2.1,?_,?_⟩
  · rw [mul_assoc]
    exact hx.2.2.1.trans (mul_le_mul_of_nonneg_left hy.2.2.1 hK.le)
  rw [mul_comm K L,mul_assoc]
  exact hy.2.2.2.trans (mul_le_mul_of_nonneg_left hx.2.2.2 hL.le)

theorem positive (h : ComparableAt l u v) (hv : ∀ᶠ x in l,0 < v x) : ∀ᶠ x in l,0 < u x := by
  obtain ⟨K,L,hK,_,hh⟩ := h.bounds
  exact (hh.and hv).mono fun _ hx => (mul_pos hK hx.2).trans_le hx.1.2.1

end ComparableAt

theorem ComparableAt.diverges (h : Comparable Z u v) (hv : Diverges Z v) : Diverges Z u := by
  obtain ⟨K,L,hK,_,hh⟩ := h.bounds
  apply tendsto_atTop.mpr
  intro A
  filter_upwards [hh,hv.eventually (eventually_ge_atTop (A/K))] with x hx hvx
  exact ((div_le_iff₀' hK).mp hvx).trans hx.2.1

theorem Slower.compare (h : Slower Z u v) (hv : Comparable Z v ψ) : Slower Z u ψ := by
  obtain ⟨K,hK,hh⟩ := hv
  intro ε hε
  filter_upwards [h (ε/K) (div_pos hε hK),hh] with x hx hy
  have he := hx.trans (mul_le_mul_of_nonneg_left hy.2.2.1 (div_pos hε hK).le)
  rwa [← mul_assoc,div_mul_cancel₀ _ hK.ne'] at he

theorem slower_iff_isLittleO (hp : ∀ᶠ x in punctured Z,0 ≤ ψ x) :
    Slower Z u ψ ↔ u =o[punctured Z] ψ := by
  rw [Asymptotics.isLittleO_iff]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε,hp] with x hx hv
    simpa only [Real.norm_eq_abs,abs_of_nonneg hv] using hx
  intro h ε hε
  filter_upwards [h hε,hp] with x hx hv
  simpa only [Real.norm_eq_abs,abs_of_nonneg hv] using hx

theorem Slower.sub_const (h : Slower Z u ψ) (hd : Diverges Z ψ) (c : ℝ) :
    Slower Z (fun x => u x - c) ψ := by
  intro ε he
  have he' := half_pos he
  filter_upwards [h _ he',hd.eventually (eventually_ge_atTop (|c|/(ε/2)))] with x hx hc
  have hh := (div_le_iff₀' he').mp hc
  exact (abs_sub _ _).trans ((add_le_add hx hh).trans (by linarith))

theorem Slower.congr (h : Slower Z u ψ) (hu : u =ᶠ[punctured Z] v) (hψ : ψ =ᶠ[punctured Z] φ) :
    Slower Z v φ := by
  intro ε he
  filter_upwards [h ε he,hu,hψ] with x hx hv hf
  rwa [← hv,← hf]

end
end ANNS.ChapterV
