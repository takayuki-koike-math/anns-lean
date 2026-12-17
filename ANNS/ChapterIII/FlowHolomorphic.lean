module

public import ANNS.ChapterIII.FlowVariation
public import ANNS.ChapterIII.DbarKernel
public import ANNS.ChapterIII.HolomorphicVector

/-! # ANNS III.1, p.368. Vanishing of the antiholomorphic variation by I.4 uniqueness -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 585000

namespace ANNS.ChapterIII.Flow

open Complex
open scoped ComplexConjugate Classical

open Function Set Filter LocalFlows ComplexTangent OneOne Jacobian
open scoped Topology ContDiff Matrix

variable {n : ℕ} {v : H n → H n} {U W : Set (H n)} {ε t : ℝ} {x : H n}
  {φ : ℝ → H n → H n}


variable (hf : IsLocalFlow v U W ε φ)
    (hs : ContDiffOn ℝ ∞ (uncurry φ) (Ioo (-ε) ε ×ˢ W))


def lifted (v : H n → H n) (p : H n × H n) :=
  (v p.1, fderiv ℝ v p.1 p.2)

theorem lifted_smooth (ho : IsOpen U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ 1 (lifted v) (U ×ˢ univ) := by
  have hs : MapsTo Prod.fst (U ×ˢ (univ : Set (H n))) U := fun _ h ↦ h.1
  have h := hv.fderiv_of_isOpen ho (m := 1) (by simp)
  exact ((hv.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).comp contDiffOn_fst hs).prodMk
    ((h.comp contDiffOn_fst hs).clm_apply contDiffOn_snd)

theorem smooth_field (ho : IsOpen U) (hv : DifferentiableOn ℂ v U) :
    ContDiffOn ℝ ∞ v U := by
  have h : AnalyticOnNhd ℂ v U := Biholomorphic.analytic_map ho hv
  exact (h.contDiffOn (n := ∞) ho.uniqueDiffOn).restrict_scalars ℝ

include hf hs in
theorem B_zero (hv : DifferentiableOn ℂ v U) (ht : t ∈ Ioo (-ε) ε)
    (hx : x ∈ W) (w : H n) : B φ x w t = 0 := by
  let γ := fun s ↦ (φ s x,B φ x w s)
  let η := fun s ↦ (φ s x,(0 : H n))
  have hγ (s : ℝ) (hs' : s ∈ Ioo (-ε) ε) : γ s ∈ U ×ˢ univ ∧
      HasDerivAt γ (lifted v (γ s)) s := by
    have hm := hf.mapsTo s hs' x hx
    have hd := hv.differentiableAt (hf.open_target.mem_nhds hm)
    refine ⟨⟨hm,trivial⟩,?_⟩
    change HasDerivAt γ (v (φ s x),fderiv ℝ v (φ s x) (B φ x w s)) s
    rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact (hf.hasDeriv x hx s hs').prodMk (variation_B hf hs hv hs' hx w)
  have hη (s : ℝ) (hs' : s ∈ Ioo (-ε) ε) : η s ∈ U ×ˢ univ ∧
      HasDerivAt η (lifted v (η s)) s := by
    refine ⟨⟨hf.mapsTo s hs' x hx,trivial⟩,?_⟩
    change HasDerivAt η (v (φ s x),fderiv ℝ v (φ s x) 0) s
    rw [map_zero]
    exact (hf.hasDeriv x hx s hs').prodMk (hasDerivAt_const _ _)
  have h := eqOn_of_eq (hf.open_target.prod isOpen_univ)
    (lifted_smooth hf.open_target (smooth_field hf.open_target hv)) isOpen_Ioo
    isPreconnected_Ioo hγ hη (show 0 ∈ Ioo (-ε) ε from ⟨neg_lt_zero.mpr hf.time_pos,hf.time_pos⟩)
    (Prod.ext rfl (initial_B hf hx w))
  exact congrArg Prod.snd (h ht)

include hf hs in
theorem barPart_zero (hv : DifferentiableOn ℂ v U) (ht : t ∈ Ioo (-ε) ε) (hx : x ∈ W) :
    barPart (φ t) x = 0 := by
  ext i j
  have h := congrFun (B_zero hf hs hv ht hx (e j)) i
  simp only [barPart,Wirtinger.Db,fderiv_apply (slice_diff hf ht hx) i,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,Matrix.zero_apply]
  simpa only [B,Pi.smul_apply,Pi.add_apply,smul_eq_mul,one_mul,div_eq_mul_inv,
    Pi.zero_apply,mul_comm (2:ℂ)⁻¹] using h

include hf hs in
theorem analytic_slice (hv : DifferentiableOn ℂ v U) (ht : t ∈ Ioo (-ε) ε) :
    AnalyticOnNhd ℂ (φ t) W := by
  apply analyticOnNhd_pi_iff.mpr
  intro i
  apply (Hartogs.separate_iff_analytic hf.open_domain).mp
  intro y hy j
  exact Holomorphic.separate_of_Db (differentiableAt_pi.mp (slice_diff hf ht hy) i)
    (congrFun (congrFun (barPart_zero hf hs hv ht hy) i) j)

end ANNS.ChapterIII.Flow
