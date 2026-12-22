module

public import ANNSUeda.Suspension.InputOrder

/-! # ANNS IV.7. The exact Ueda type from a nontrivial iterate tangent to the identity. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open SmoothCurve
variable {q n : ℕ} {H : ℂ → ℂ}

theorem has_order_of_return (hq : 0 < q) (hm : S.μ^q = 1)
    (hc : Jet.Contact ((S.f : ℂ → ℂ)^[q]) id (n+1) H) : HasOrder S.center n := by
  obtain ⟨b,L,_,h,_⟩ := S.germ.approximate hq hm hc
  exact (S.input_order b (S.root_unit hq hm) h).attains.exists_order

theorem exact_type_of_return (hq : 0 < q) (hm : S.μ^q = 1)
    (hn : 0 < n) (hc : Jet.Contact ((S.f : ℂ → ℂ)^[q]) id (n+1) H) (h0 : H 0 ≠ 0) :
    FiniteType S.center n := by
  refine ⟨hn,S.has_order_of_return hq hm hc,?_⟩
  intro h
  obtain ⟨L⟩ := S.flat_jet (S.root_unit hq hm) (Nat.succ_pos n) h
  exact h0 (L.obstruction hm hc)

/-- The first nonlinear order of the return is resonant. -/
theorem return_resonance
    (hc : Jet.Contact ((S.f : ℂ → ℂ)^[q]) id (n+1) H) (h0 : H 0 ≠ 0) :
    S.μ^n = 1 := by
  have ha : AnalyticAt ℂ S.f 0 := S.germ.regular _ S.germ.zero
  have hb := S.germ.iterate_analytic q
  have hq := S.germ.iterate_fixed_zero q
  obtain ⟨A,ha',he⟩ := Jet.precompose hc ha (show S.f 0 = 0 from S.germ.fixed)
  obtain ⟨B,hb',hf⟩ := Jet.substitute hq hb ha hc
  have hh := Jet.leading ((show AnalyticAt ℂ ((S.f : ℂ → ℂ)^[q]) (S.f 0) by
    rw [show S.f 0 = 0 from S.germ.fixed]; exact hb).comp ha) ha
    (show Jet.Contact (((S.f : ℂ → ℂ)^[q]) ∘ S.f) S.f (n+1) A from ha')
  have hj := Jet.leading ((show AnalyticAt ℂ S.f ((S.f : ℂ → ℂ)^[q] 0) by
    rw [show (S.f : ℂ → ℂ)^[q] 0 = 0 from hq];exact ha).comp hb) ha hb'
  have ev : (S.f : ℂ → ℂ)^[q] ∘ S.f = S.f ∘ (S.f : ℂ → ℂ)^[q] :=
    (iterate_succ (S.f : ℂ → ℂ) q).symm.trans (iterate_succ' _ _)
  rw [ev,hj,he,hf] at hh
  have h1 := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (n+1).factorial_ne_zero) hh
  have h2 : S.μ^(n+1) = S.μ := mul_right_cancel₀ h0 h1.symm
  rw [pow_succ] at h2
  exact mul_right_cancel₀ S.germ.nonzero (h2.trans (one_mul _).symm)

end Data

end
end ANNS.ChapterIV.Suspension
