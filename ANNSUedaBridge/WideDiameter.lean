module

public import ANNSUedaBridge.WideThreshold

/-! # ANNS III.3.11. Uniform approximation by a translation, including the whole prescribed substrip. -/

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

theorem Wide.data (a : Wide V F θ r) (l : ν ≤ r) :
    DifferentiableOn ℂ F (strip ν) :=
  (a.hol.mono (fun z hz => (show |z.im| < ν from hz).le.trans l :
    strip ν ⊆ band r)).differentiableOn

theorem Wide.to_local (a : Wide V F θ r) (p : 0 < ν) (l : 0 < ε) (b : wideWidth ν ε ≤ r) :
    DifferentiableOn ℂ F (strip ν) ∧ (∀ z ∈ strip ν, ‖F z - (z+θ)‖ < ε) := by
  have t := (max_le_iff.mp (max_le_iff.mp b).2).1
  exact ⟨a.data (by linarith),fun z hz => a.small l b (show |z.im| ≤ ν from
    (show |z.im| < ν from hz).le)⟩

theorem wide_restriction {R : ℝ} (p : 0 < r) (l : r < R) (n : (V:CircleDeg1Lift).translationNumber = θ)
    (a : DifferentiableOn ℂ F (strip R)) (b : InjOn F (strip R))
    (u : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) : Wide V F θ r := by
  have j : band r ⊆ strip R := fun _ hz => (show _ ≤ r from hz).trans_lt l
  exact ⟨p,fun _ hz => a.analyticAt ((strip_open R).mem_nhds (j hz)),b.mono j,u,n⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
