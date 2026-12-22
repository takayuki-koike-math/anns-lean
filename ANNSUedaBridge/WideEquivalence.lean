module

public import ANNSUedaBridge.WideConverse

/-! # ANNS III.3.11. Equivalence of the large-width and small-perturbation formulations. -/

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

/-- Every width admits an example satisfying P. -/
def ArbitrarilyWide (θ : ℝ) (P : CircleDeg1Liftˣ → Prop) :=
  ∀ r : ℝ, 0 < r → ∃ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ), Wide V F θ r ∧ P V

/-- In every given strip there are arbitrarily small examples satisfying P. -/
def ArbitrarilyClose (θ : ℝ) (P : CircleDeg1Liftˣ → Prop) :=
  ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε →
    ∃ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ), (V:CircleDeg1Lift).translationNumber = θ ∧
      DifferentiableOn ℂ F (strip r) ∧ (∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ)) ∧
      (∀ z ∈ strip r, ‖F z - (z+θ)‖ < ε) ∧ P V

theorem wide_iff_close (θ : ℝ) (P : CircleDeg1Liftˣ → Prop) :
    ArbitrarilyWide θ P ↔ ArbitrarilyClose θ P := by
  constructor
  · intro a ν v ε p
    have q : 0 < wideWidth ν ε := (by norm_num : (0:ℝ)<2).trans_le (le_max_left _ _)
    obtain ⟨V,F,g,u⟩ := a _ q
    obtain ⟨h,w⟩ := g.to_local v p le_rfl
    exact ⟨V,F,g.number,h,g.real,w,u⟩
  · intro a r v
    obtain ⟨V,F,e,h,u,b,l⟩ := a (r+2) (by linarith) (1/2) (by norm_num)
    exact ⟨V,F,wide_of_close v e h u b,l⟩

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
