module

public import ANNS.ChapterIII.HardyTailFunction
public import ANNS.ChapterIII.HardyDivision

/-! # ANNS III.1.28. Holomorphic division on a fixed product neighbourhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open Oka.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K U : Set E} {r ρ : ℝ} {f g : E × W Unit → ℂ}

open UniformSpace
variable [CompactSpace ↥(closure U)] {hr : 0 < r} [FiniteDimensional ℂ E]
    {κ : ℝ≥0} {b : E × W Unit → ℂ}

theorem division_on_cylinder (hU : IsOpen U) (n : ℕ) (hb : RegularOn (closure U) r b)
    (hκ : κ < 1) (h : ∀ p ∈ U ×ˢ ball 0 r, ‖b p‖ ≤ r^n * κ)
    (g : X (closure U) Unit hr) :
    ∃ (x : X (closure U) Unit hr) (c : ℕ → E → ℂ),
    ‖x‖ ≤ ((r^n)⁻¹ * ‖g‖) / (1 - (κ : ℝ)) ∧
    AnalyticOnNhd ℂ (function x) (U ×ˢ ball 0 r) ∧
    (∀ k, AnalyticOnNhd ℂ (c k) U) ∧
    ∀ p ∈ U ×ˢ ball 0 r, function g p = ((line.symm p.2)^n - b p) * function x p +
      ∑ k ∈ Finset.range n, c k p.1 * (line.symm p.2)^k := by
  obtain ⟨x,hx,_,_,hN⟩ := division_X n hb hκ h g
  obtain ⟨c,hc,he⟩ := polynomial_of_QX_eq_zero n _ hU subset_closure hx
  refine ⟨x,c,hN.trans (div_le_div_of_nonneg_right (formula_119 n g)
    (sub_nonneg.mpr (show (κ : ℝ) < 1 from hκ).le)),
    function_analytic x hU subset_closure,hc,?_⟩
  intro p hp
  have hs (a d : X (closure U) Unit hr) :
      function (a-d) p = function a p - function d p := map_sub (extendFunctional _) a d
  have h' := he p hp
  have hK : p ∈ closure U ×ˢ ball 0 r := ⟨subset_closure hp.1,hp.2⟩
  rw [hs,hs,function_MX _ _ hK,multiply_function _ _ hK,← sub_mul] at h'
  exact (sub_eq_iff_eq_add'.mp h')

end ANNS.ChapterIII.Hardy
