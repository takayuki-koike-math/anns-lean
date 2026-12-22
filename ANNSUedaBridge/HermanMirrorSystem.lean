module

public import ANNSUedaBridge.HermanMirrorRatio

/-! # ANNS III.3.11. Real coordinates for a prescribed pair of reflected equations. -/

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
open Renormalization Complex
open scoped ComplexConjugate NNReal
variable {A M N r u v : ℝ} {z w a b c d : ℂ} {F G H J U V : ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
structure RealCorrection (A M : ℝ) (F G : ℂ → ℂ) (P : ℂ ≃ₜ ℂ) : Prop where
  near : ∀ z : ℂ, ‖P z-z‖ ≤ 8*M
  shift : ∀ z : ℂ, P (z + A) = P z + A
  mirror : ∀ z : ℂ, P (conj z) = conj (P z)
  pullback : ∀ (z : ℂ) (χ : ℂ → ℂ) (a b : ℂ),
    HasFDerivAt χ (jac a b) (P.symm z) → MirrorRatio F G (P.symm z) a b →
    DifferentiableAt ℂ (χ ∘ P.symm) z

theorem real_correction (p : 0 < A) (d : Source A M F) (e : Source A M G)
    (m : M ≤ 1/16) : ∃ P, RealCorrection A M F G P := by
  obtain ⟨U,V,H,u,t⟩ := system p d e (by linarith)
  obtain ⟨P,hP⟩ := balanced_chart u (by linarith)
  refine ⟨P,fun z => ?_,fun z => ?_,fun z => ?_,?_⟩
  · rw [hP,add_sub_cancel_left]
    exact (balance_bound u.bound z).trans_eq (by ring)
  · rw [hP,hP,balance_period u.period z,add_right_comm]
  · rw [hP,hP,balance_real,map_add]
  intro z χ a b j h
  have w (x) := add_nonzero ((e.bound envelope_le x).trans_lt (by linarith))
  exact (straighten (balance_nonzero u (by linarith) _) (chart_diff u hP _)
    j (h.solution t w)).differentiableAt
end Herman
end
end ANNS.ChapterIII.Dynamics
