module

public import ANNSUedaBridge.HermanQuotientReturns
public import ANNSUedaBridge.HermanRowsInduction

/-! # ANNS III.3.11. Uniformity of the width theorem for all Gauss tails. -/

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
theorem uniform_tails :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ θ, IsHerman θ →
      ∀ (m : ℕ) (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (r : ℝ), R ≤ r →
        Wide V F (alpha θ m) r → RotationConjugate V (alpha θ m) := by
  obtain ⟨_,p,b⟩ := uniform_step
  obtain ⟨s,e,h⟩ := uniform_width p b
  obtain ⟨M,_,f⟩ := padded_margin s e
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro θ hθ m V F r t g
  obtain ⟨o,w⟩ := f _ (alpha_pos hθ.1 m) (alpha_lt _ _)
  exact h θ hθ m V s le_rfl (ready_of_wide g e o (w.trans ((le_max_right _ _).trans t)))

theorem Circuit.global_analytic (c : Circuit V H θ) (h : IsHerman θ) :
    RotationConjugate V (alpha θ 0) := by
  obtain ⟨R,p,a⟩ := uniform_tails
  obtain ⟨k,W,J,u,q⟩ := (c.wide_returns p).exists
  exact q (a θ h _ W J R le_rfl u)
end Herman
end
end ANNS.ChapterIII.Dynamics
