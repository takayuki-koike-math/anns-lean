module

public import ANNS.ChapterIII.PlanarRungeResolvent

/-! # ANNS III.2, p. 518. Vanishing of every obstruction annihilating the exterior resolvents. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
open scoped ContinuousMap
namespace ANNS.ChapterIII.PlanarRunge

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

variable {K : Set ℂ} {c : ℂ}

variable [CompactSpace K] (hf : AnalyticOnNhd ℂ f K)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : C(K,ℂ) →L[ℂ] E) (hL : ∀ z ∉ K,L (kernel K z) = 0)

include hL in
omit [CompactSpace K] in
theorem image_outside (hz : z ∉ K) :
    L (divDiff hf z) = -L (restrict hf * kernel K z) := by
  rw [outside_formula hf hz,map_sub,map_smul,hL z hz,smul_zero,zero_sub]

include hL in
theorem entire : Differentiable ℂ (L ∘ divDiff hf) := by
  intro z
  by_cases hz : z ∈ K
  · exact L.differentiableAt.comp z (hasDeriv hf (hf z hz)).differentiableAt
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr ‹CompactSpace K›
  have hd : DifferentiableAt ℂ (fun w => -L (restrict hf * kernel K w)) z :=
    (L.differentiableAt.comp z (differentiableAt_const (restrict hf) |>.mul
      (derivative_kernel hz))).neg
  exact hd.congr_of_eventuallyEq
    ((hk.isClosed.isOpen_compl.eventually_mem hz).mono fun _ hw => image_outside hf L hL hw)

include hL in
/-- Apply Liouville to z times the class of the divided difference. It is zero at
the origin and tends to the negative of the class of f at infinity. -/
theorem obstruction : L (restrict hf) = 0 := by
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr ‹CompactSpace K›
  have h : Differentiable ℂ (fun z : ℂ => z • L (divDiff hf z)) :=
    differentiable_id.smul (entire hf L hL)
  have ht : Tendsto (fun z : ℂ => z • L (divDiff hf z)) (cocompact ℂ)
      (𝓝 (-L (restrict hf))) := by
    have hh := (L.continuous.tendsto _).comp
      (tendsto_const_nhds (x:=restrict hf) |>.mul (scale_limit K))
    rw [mul_one] at hh
    apply hh.neg.congr'
    filter_upwards [hk.compl_mem_cocompact] with z hz
    change -L (restrict hf * (z • kernel K z)) = z • L (divDiff hf z)
    rw [image_outside hf L hL hz,mul_smul_comm,map_smul,smul_neg]
  simpa using (h.apply_eq_of_tendsto_cocompact 0 ht).symm

theorem closure (S : Submodule ℂ C(K,ℂ))
    (hk : ∀ z ∉ K,kernel K z ∈ S.topologicalClosure) :
    restrict hf ∈ S.topologicalClosure := by
  let T := S.topologicalClosure
  let _ : IsClosed (T : Set C(K,ℂ)) := S.isClosed_topologicalClosure
  apply (Submodule.Quotient.mk_eq_zero T).mp
  exact obstruction hf T.mkQL (fun z hz => (Submodule.Quotient.mk_eq_zero T).mpr (hk z hz))

end ANNS.ChapterIII.PlanarRunge
