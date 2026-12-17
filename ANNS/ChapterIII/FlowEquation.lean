module

public import ANNS.ChapterIII.FlowHolomorphic

/-! # ANNS III.1, pp.367–369. Formula (123) and holomorphic local inverses in real time -/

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

theorem real_field (u : H n) :
    partialZ u + bar (partialZ u) = realIn u := by
  have he : bar (partialZ u) = partialBar (conj u) := by
    ext i <;> simp [bar,partialZ,lift10,partialBar,lift01,map_ofNat]
  have h := decomposition (realIn u)
  rw [dz_realIn,dzBar_realIn] at h
  rw [he,h]

theorem formula_123 (ho : IsOpen U) (hv : DifferentiableOn ℂ v U) (hx : x ∈ U) :
    ∃ ε W φ, x ∈ W ∧ IsLocalFlow v U W ε φ ∧
      ContDiffOn ℝ ∞ (uncurry φ) (Ioo (-ε) ε ×ˢ W) ∧
      (∀ z ∈ W, φ 0 z = z) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ z ∈ W, ∀ i : Fin n,
        HasDerivAt (fun s ↦ φ s z i) (v (φ t z) i) t) ∧
      (∀ t ∈ Ioo (-ε) ε, AnalyticOnNhd ℂ (φ t) W) ∧
      (∀ t ∈ Ioo (-ε) ε, ∀ z ∈ W, φ t z ∈ W → φ (-t) (φ t z) = z) := by
  obtain ⟨ε,W,φ,hx',hf,hs,_,hadd⟩ := ChapterI.corollary_4_19 ho (smooth_field ho hv) hx
  refine ⟨ε,W,φ,hx',hf,hs,hf.initial,?_,fun _ ht ↦ analytic_slice hf hs hv ht,?_⟩
  · exact fun t ht z hz i ↦ (hasDerivAt_pi.mp (hf.hasDeriv z hz t ht)) i
  · intro t ht z hz hm
    have hn : -t ∈ Ioo (-ε) ε := by
      constructor <;> linarith [ht.1,ht.2]
    have h0 : t + -t ∈ Ioo (-ε) ε := by
      rw [add_neg_cancel]
      exact ⟨neg_lt_zero.mpr hf.time_pos,hf.time_pos⟩
    rw [hadd t ht (-t) hn z hz h0 hm,add_neg_cancel,hf.initial z hz]

end ANNS.ChapterIII.Flow
