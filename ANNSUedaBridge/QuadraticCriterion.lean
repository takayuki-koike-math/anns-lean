module

public import ANNSUedaBridge.QuadraticGrowth

/-! # ANNS III.3.12. The quadratic criterion and transfer to arbitrary germs. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Quadratic
open SmallCycles
variable {θ : ℝ} {μ c : ℂ} {f g h : ℂ → ℂ} {n : ℕ}

open Brjuno

theorem cremer (h : Irrational θ) {A : ℝ} (ha : 1 < A)
    (hc : Cremer 2 A (rot θ)) : ¬ Linearizable θ ∧ ¬ IsBrjuno θ := by
  refine obstruction h fun r hr => ?_
  obtain ⟨n,hn,t⟩ := hc.index hr 0
  have hu : 0 ≤ bound 2 (rot θ) n := by unfold bound; positivity
  exact ⟨n,hn,(le_mul_of_one_le_left hu (one_le_pow₀ ha.le)).trans_lt t⟩

theorem universal_case (u : (θ : Angles) ∈ universal) : ¬ Linearizable θ ∧ ¬ IsBrjuno θ :=
  cremer ((irrational_iff θ).mp u.1) one_lt_two (u.2 _ le_rfl _ one_lt_two)

/-- The finite estimate is needed only in the forward implication. -/
theorem iff_brjuno (h : Irrational θ) (bc : FiniteEstimate θ) :
    Linearizable θ ↔ IsBrjuno θ := ⟨necessary bc h,of_brjuno h⟩

theorem iff_marmi (h : Irrational θ) (bc : FiniteEstimate θ) :
    (∃ k, Linearizing (marmi θ) (rot θ) k) ↔ IsBrjuno θ :=
  (marmi_iff θ).symm.trans (iff_brjuno h bc)

end Quadratic

open SmallCycles
variable {θ : ℝ}

/-- Remark III.3.12, with the exact additional source [BC] explicit.
Use remark_3_12_sufficient for the unconditional analytic result. -/
theorem remark_3_12 (h : Irrational θ) (bc : Quadratic.FiniteEstimate θ) :
    (Quadratic.Linearizable θ ↔ IsBrjuno θ) ∧
    (Quadratic.Linearizable θ ↔ ∀ f : ℂ → ℂ, AnalyticAt ℂ f 0 → f 0 = 0 →
      deriv f 0 = rot θ → ∃ g, Linearizing f (rot θ) g) := by
  refine ⟨Quadratic.iff_brjuno h bc,?_,fun a =>
    a _ (Quadratic.analytic θ) (Quadratic.zero θ) (Quadratic.first θ)⟩
  intro l f ha hz hd
  exact (remark_3_12_sufficient h (Quadratic.necessary bc h l) ha hz
    (hd.trans (rot_real θ))).imp fun _ w => w.1

end
end ANNS.ChapterIII.Dynamics
