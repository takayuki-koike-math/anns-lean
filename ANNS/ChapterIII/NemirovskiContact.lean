module

public import ANNS.ChapterIII.NemirovskiMaximum

/-! # ANNS III.2.191. A maximum on the interior of a compact band, using a smooth penalty depending only on the level. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1730000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Filter Function
open scoped ContDiff Topology
variable {X : Type} [TopologicalSpace X] {ψ g : X → ℝ} {x y : X} {a b t : ℝ}
variable {V W U K M : Set X}

def slab (ψ : X → ℝ) (a : ℝ) : Set X := ψ ⁻¹' Icc (-a) 0

def strip (ψ : X → ℝ) (a : ℝ) : Set X := ψ ⁻¹' Ioo (-a) 0

omit [TopologicalSpace X] in
theorem strip_slab : strip ψ a ⊆ slab ψ a := preimage_mono Ioo_subset_Icc_self

theorem contact (c : Continuous ψ) (k : IsCompact (slab ψ a))
    (p : x ∈ strip ψ a) (h : ContinuousOn g (strip ψ a)) :
    ∃ y ∈ strip ψ a, ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ IsLocalMax (fun z => g z - q (ψ z)) y := by
  obtain ⟨δ,d,w⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (isOpen_Ioo.mem_nhds (show ψ x ∈ Ioo (-a) 0 from p))
  let B := ψ ⁻¹' Metric.closedBall (ψ x) δ
  have s : B ⊆ strip ψ a := preimage_mono w
  have hb : IsCompact B :=
    k.of_isClosed_subset (Metric.isClosed_closedBall.preimage c) (s.trans strip_slab)
  have hx : x ∈ B := Metric.mem_closedBall_self d.le
  have j := h.mono s
  obtain ⟨m,_,u⟩ := hb.exists_isMaxOn ⟨x,hx⟩ j
  let C := (g m + 1 - g x) / δ^2
  let q : ℝ → ℝ := fun t => C * (t - ψ x)^2
  have qx : q (ψ x) = 0 := by simp [q]
  have hq : ContDiff ℝ ∞ q := by unfold q; fun_prop
  obtain ⟨y,hy,v⟩ := hb.exists_isMaxOn ⟨x,hx⟩ (j.sub (hq.continuous.comp c).continuousOn)
  refine ⟨y,s hy,q,hq,?_⟩
  have i : dist (ψ y) (ψ x) < δ := by
    apply lt_of_le_of_ne (Metric.mem_closedBall.mp hy)
    intro e
    rw [Real.dist_eq] at e
    have o : q (ψ y) = g m + 1 - g x := by
      change _ / δ^2 * _ = _
      rw [← sq_abs (ψ y - ψ x),e,div_mul_cancel₀ _ (pow_ne_zero _ d.ne')]
    have r : g x - q (ψ x) ≤ g y - q (ψ y) := v hx
    rw [qx,o] at r
    linarith [show g y ≤ g m from u hy]
  apply v.isLocalMax
  exact c.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds_of_mem i)

end ANNS.ChapterIII.Nemirovski

