module

public import ANNS.ChapterI.GreeneBarrierBound

/-! # Affine coordinates, smooth test cutoffs and local barriers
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

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

def affine (i : Fin n) (x y : Chart n) : ℝ := y i - x i

theorem smooth_affine (i : Fin n) (x : Chart n) : ContDiff ℝ ∞ (affine i x) :=
  (ContinuousLinearMap.proj i : Chart n →L[ℝ] ℝ).contDiff.sub contDiff_const

theorem derivative_affine (i : Fin n) (x y v : Chart n) :
    fderiv ℝ (affine i x) y v = v i := by
  have h := (ContinuousLinearMap.proj i : Chart n →L[ℝ] ℝ).hasFDerivAt (x := y)
  exact congrArg (fun z : Chart n →L[ℝ] ℝ ↦ z v) (h.sub_const (x i)).fderiv

theorem rd_affine (i j : Fin n) (x y : Chart n) :
    rd j (affine i x) y = if i = j then 1 else 0 := by
  simp [rd,derivative_affine,Pi.single_apply]

theorem real_cutoff (ho : IsOpen U) (hs : K ⊆ U) (hc : IsCompact K) :
    ∃ b : Chart n → ℝ,ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ U ∧
      ∀ x ∈ K,b =ᶠ[𝓝 x] (fun _ ↦ 1) := by
  obtain ⟨c,hc',ht,hu,he⟩ := cutoff_window ho hs hc
  have h := comp_support Complex.reCLM (map_zero _) c
  refine ⟨_,Complex.reCLM.contDiff.comp hc',ht.of_isClosed_subset (isClosed_tsupport _) h,
    h.trans hu,fun x hx ↦ ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp (he hx)] with y hy
  change (c y).re = 1
  rw [show c y = 1 from hy,Complex.one_re]

theorem real_smooth_global (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hs : tsupport f ⊆ U) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact hf.contDiffAt (ho.mem_nhds hy)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun ht ↦ hy (hs ht)))

namespace Divergence
variable {P : Divergence n}

theorem energy_affine (P : Divergence n) (i : Fin n) (x y : Chart n) :
    P.energy (affine i x) (affine i x) y = P.a y i i := by
  simp [energy,rd_affine,mul_ite]

theorem Good.barrier (h : P.Good U) (ho : IsOpen U) (hx : x ∈ U) (i : Fin n) :
    ∃ w : Chart n → ℝ,ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ U ∧
      0 < w x ∧ 1 < P.weighted w x := by
  let z := affine i x
  let a := (P.ρ x * P.a x i i)⁻¹
  have hp : 0 < P.ρ x * P.a x i i :=
    mul_pos (h.positive x hx) (h.definite x hx).diag_pos
  let v := fun y ↦ 1 + (-a) * (z y)^2
  have hz : z x = 0 := sub_self _
  have hZ : ContDiff ℝ ∞ z := smooth_affine _ _
  have hv : ContDiff ℝ ∞ v := contDiff_const.add (contDiff_const.mul (hZ.pow 2))
  obtain ⟨b,hb,hc,hs,he⟩ := real_cutoff ho (singleton_subset_iff.mpr hx) isCompact_singleton
  let w := fun y ↦ b y * v y
  have he' : w =ᶠ[𝓝 x] v := by
    filter_upwards [he x (mem_singleton x)] with y hy
    simp [w,hy]
  refine ⟨w,hb.mul hv,hc.mul_right,(tsupport_mul_subset_left (g := v)).trans hs,
    by rw [he'.eq_of_nhds]; simp [v,hz],?_⟩
  rw [Divergence.weighted,P.delta_congr he']
  have hm := h.delta_add ho (contDiffOn_const (c := (1:ℝ)))
    ((contDiffOn_const (c := -a)).mul (hZ.pow 2).contDiffOn) hx
  change P.delta v x = _ at hm
  rw [hm,P.delta_const,h.delta_scale ho (hZ.pow 2).contDiffOn _ hx,
    h.delta_sq ho hZ.contDiffOn hx,hz,P.energy_affine]
  simp only [Pi.zero_apply,zero_add,mul_zero,zero_mul,zero_sub,mul_neg,neg_mul,neg_neg]
  have hi : P.ρ x * a * P.a x i i = 1 := by
    unfold a
    rw [mul_right_comm,mul_inv_cancel₀ hp.ne']
  linarith

end Divergence

end ANNS.GreeneWu
