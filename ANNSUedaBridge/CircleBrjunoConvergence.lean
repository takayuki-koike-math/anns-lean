module

public import ANNSUedaBridge.CircleBrjunoProcess

/-! # ANNS III.3.11. Uniform convergence on a fixed closed band. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}
variable {K : ℕ → ℂ → ℂ}

theorem Process.cauchy (p : Process F θ t i K) (h : Room θ t i) :
    UniformCauchySeqOn K atTop (band (36*t)) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨l,hl⟩ := ((reserve_vanish h.irr h.arith).2.eventually (gt_mem_nhds hε)).exists
  have w (m n : ℕ) (hm : l ≤ m) (h' : m ≤ n) (z : ℂ) (hz : z ∈ band (36*t)) :
      dist (K n z) (K m z) < ε := by
    apply (p.travel h h' hz).trans_lt
    exact ((sub_le_self _ (reserve_nonneg _ _)).trans
      (reserve_mono h.irr h.arith (hm.trans (Nat.le_add_left _ _)))).trans_lt hl
  refine ⟨l,?_⟩
  intro m hm n hn z hz
  rcases le_total n m with h'|h'
  · exact w n m hn h' z hz
  · rw [dist_comm]
    exact w m n hm h' z hz

theorem Process.limit (p : Process F θ t i K) (h : Room θ t i) :
    ∃ H, TendstoUniformlyOn K H atTop (band (36*t)) ∧
      ∀ z ∉ band (36*t), H z = z := by
  have c := p.cauchy h
  have e (z : ℂ) : ∃ w, (z ∈ band (36*t) → Tendsto (fun n => K n z) atTop (𝓝 w)) ∧
      (z ∉ band (36*t) → w = z) := by
    by_cases hz : z ∈ band (36*t)
    · obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (c.cauchySeq hz)
      exact ⟨w,fun _ => hw,fun h => (h hz).elim⟩
    · exact ⟨z,fun b => (hz b).elim,fun _ => rfl⟩
  choose H a b using e
  exact ⟨H,c.tendstoUniformlyOn_of_tendsto a,b⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
