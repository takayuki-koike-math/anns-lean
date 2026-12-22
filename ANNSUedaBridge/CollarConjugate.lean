module

public import ANNSUedaBridge.CollarInitial
public import ANNSUedaBridge.WeldingConjugate

/-! # ANNS III.3.12. Reflecting a normalized germ and its divided difference. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}


open scoped ComplexConjugate

theorem flip_diff (h : HasDerivAt F z (conj w)) :
    HasDerivAt (Welding.flip F) (conj z) w := by
  rw [← hasDerivWithinAt_univ]
  exact Welding.flip_derivative (V := univ) h.hasDerivWithinAt (Eventually.of_forall
    fun _ => mem_univ _)

theorem flip_reg (h : AnalyticAt ℂ F (conj z)) : AnalyticAt ℂ (Welding.flip F) z := by
  have h' : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ F (conj w) :=
    continuous_conj.continuousAt.eventually h.eventually_analyticAt
  have d : DifferentiableOn ℂ (Welding.flip F) {w | AnalyticAt ℂ F (conj w)} :=
    fun w hw => (flip_diff (show AnalyticAt ℂ F (conj w) from hw).differentiableAt.hasDerivAt
      ).differentiableAt.differentiableWithinAt
  exact d.analyticAt h'

theorem flip_first (h : AnalyticAt ℂ F 0) :
    deriv (Welding.flip F) 0 = conj (deriv F 0) :=
  (flip_diff (w := 0) (by simpa using h.differentiableAt.hasDerivAt)).deriv

theorem flip_germ (d : BoundedGerm μ F) : BoundedGerm (conj μ) (Welding.flip F) := by
  refine ⟨fun z hz => flip_reg (d.1 _ (by simpa using hz)),by simp [Welding.flip,d.2.1],?_,
    fun z hz => ?_⟩
  · rw [flip_first (d.1 _ (by simp)),d.2.2.1]
  rw [Welding.flip,norm_conj]
  exact d.2.2.2 _ (by simpa using hz)

end Renormalization
end
end ANNS.ChapterIII.Dynamics
