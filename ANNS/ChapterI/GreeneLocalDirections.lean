module

public import ANNS.ChapterI.GreenePointDescent

/-! # Every nonzero direction is detected by a local solution
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open ContDiffMapSupportedIn
variable {n : ℕ} {D K : Compacts (Chart n)} {x v : Chart n} {i : Fin n}
    {T : SmoothSupported.Space D →L[ℝ] ℝ}
variable {U : Set (Chart n)} {f : Chart n → ℝ} {P : Divergence n}

namespace Divergence

theorem Good.delta_sub (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {g : Chart n → ℝ} (hg : ContDiffOn ℝ ∞ g U) (hx : x ∈ U) :
    P.delta (f-g) x = P.delta f x - P.delta g x := by
  have ha := h.delta_add ho hf ((contDiffOn_const (c := (-1:ℝ))).mul hg) hx
  rw [h.delta_scale ho hg _ hx] at ha
  simpa only [neg_one_mul,sub_eq_add_neg] using! ha

/-- No boundary regularity or local coordinates for the operator are assumed. -/
theorem Good.direction (h : P.Good U) (ho : IsOpen U) (hx : x ∈ U) (hv : v ≠ 0) :
    ∃ V : Set (Chart n),IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ f : Chart n → ℝ,ContDiffOn ℝ ∞ f V ∧ EqOn (P.delta f) 0 V ∧ fderiv ℝ f x v ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i,v i ≠ 0 := by
    by_contra! H
    exact hv (funext H)
  obtain ⟨D,hd,hs,⟨S⟩⟩ := h.local_solver ho hx i
  let V := interior (D : Set (Chart n))
  have hV : V ⊆ U := interior_subset.trans hs
  obtain ⟨u,T,hT⟩ := S.jet (h.mono hV) isOpen_interior interior_subset hd v
  by_contra! H
  apply h.no_derivative (T := T) ho hx hd hi
  intro b g W hw hx' hg hb
  obtain ⟨A,ha,ha',hxA⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem (isOpen_interior.mem_nhds hd) (hw.mem_nhds hx')) hb)
  have hv' : A ⊆ V := fun _ hy ↦ (ha hy).1.1
  have hw' : A ⊆ W := fun _ hy ↦ (ha hy).1.2
  have hs' := hv'.trans hV
  obtain ⟨hu,he,ht⟩ := hT b
  have h1 := hu.mono hv'
  have h2 := hg.mono hw'
  have hz : EqOn (P.delta (u b-g)) 0 A := by
    intro y hy
    rw [(h.mono hs').delta_sub ha' h1 h2 hy]
    apply sub_eq_zero.mpr
    exact mul_left_cancel₀ (h.positive _ (hs' hy)).ne' ((he (hv' hy)).trans (ha hy).2)
  have h' := H A ha' hxA hs' _ (h1.sub h2) hz
  change fderiv ℝ (u b-g) x v = 0 at h'
  rw [fderiv_sub ((h1.contDiffAt (ha'.mem_nhds hxA)).differentiableAt (by simp))
    ((h2.contDiffAt (ha'.mem_nhds hxA)).differentiableAt (by simp)),
    sub_apply,sub_eq_zero] at h'
  exact ht.trans h'

end Divergence

end ANNS.GreeneWu
