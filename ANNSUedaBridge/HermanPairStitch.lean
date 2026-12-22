module

public import ANNSUedaBridge.HermanPairExistence

/-! # ANNS III.3.11. A single tolerance suffices for the given target strip. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r R d K C : ℝ}
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
theorem ReturnPair.stitch (q : ReturnPair P Q F G (r+100) b d)
    (p : Slopes K) (s : 1 ≤ r) (y : d ≤ 1/20000)
    (l : (r+100)*(8*rowMass K d) ≤ 1/20000) :
    Stitch P F (joinPeriod (r+100) (discrepancy P F))
      (barSeries (r+100) (discrepancy P F)) (dzSeries (r+100) (discrepancy P F)) r
      (rowMass K d) := by
  have h := q.first
  obtain ⟨a,v⟩ := p.sources (by linarith) h
  refine ⟨fun z => (h.join_near z).trans y,h.join_mirror (by linarith) q.real,?_,a,v,
    fun _ j => p.local_ratio h s j,l⟩
  intro z m
  obtain ⟨k,t⟩ := join_seam (by linarith : 1 ≤ r+100) (discrepancy P F) m
  rw [k,t,discrepancy,sub_add_cancel]

theorem pair_tolerance (s : 1 ≤ r) :
    ∃ d, 0 < d ∧ d ≤ 1/100000 ∧ ∀ (P Q : CircleDeg1Liftˣ) (F G : ℂ → ℂ) b,
      ReturnPair P Q F G (r+100) b d → ∃ B, PeriodChart P F B r := by
  obtain ⟨N,p⟩ := some_slopes
  obtain ⟨ε,q,b⟩ := p.tolerance
  let d := 2*(ε/(r+100)^2)
  have w : d ≤ 1/100000 := by
    unfold d
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [b.1]
  exact ⟨d,by unfold d; positivity,w,fun _ _ _ _ _ a =>
    (a.stitch p s (by linarith) (b.pay (by linarith))).exists_chart s⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
