module

public import ANNSUedaBridge.HermanPairCompatible

/-! # ANNS III.3.11. At any prescribed height the two returns have compatible coordinates. -/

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
def Prepared (P Q : CircleDeg1Liftˣ) (r : ℝ) : Prop :=
  ∃ F G b d B A, ReturnPair P Q F G (r+100) b d ∧ d ≤ 1/100000 ∧
    PeriodChart P F B r ∧ Compatible P B A

theorem Circuit.prepared (c : Circuit V H θ) (s : 1 ≤ r) :
    ∀ᶠ k in atTop, ∃ x, Prepared (localReturn V θ (2*k) x) (localReturn V θ (2*k+1) x) r := by
  obtain ⟨d,p,u,w⟩ := pair_tolerance s
  filter_upwards [c.pairs (show 0 < r+100 by linarith) p (by linarith)] with k a
  obtain ⟨x,F,G,b,q⟩ := a
  obtain ⟨B,j⟩ := w _ _ _ _ _ q
  obtain ⟨A,i⟩ := q.compatible j s
  exact ⟨x,F,G,b,d,B,A,q,u,j,i⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
