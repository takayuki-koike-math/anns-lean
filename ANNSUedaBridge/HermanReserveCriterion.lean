module

public import ANNSUedaBridge.HermanReserveStep

/-! # ANNS III.3.11. The remaining analytic implication requires no choice of an infinite tower. -/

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
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
variable {α β ε H : ℝ} {z : ℂ}

/-- One analytic task, at scale H, with no growth constants or
continued fraction bookkeeping left in the width estimates. -/
def CanInduce (ε : ℝ) : Prop :=
  ∀ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (α r : ℝ), 1 ≤ r →
    Quiet V F α ε (r+100) →
    ∃ (W : CircleDeg1Liftˣ) (G : ℂ → ℂ), ForwardStep V W α ∧
      Wide W G (Int.fract α⁻¹) r

theorem single_of_induction (e : 0 < ε) (u : CanInduce ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ α : ℝ, Irrational α → 0 < α → α < 1 → SingleStep padded (4*C) C α := by
  obtain ⟨C,p,b⟩ := one_window e
  refine ⟨C,by linarith,?_⟩
  intro α h v l V r t a
  obtain ⟨s,F,d,j,f⟩ := b α h v l V r t a
  have y : 0 < Int.fract α⁻¹ := lt_of_le_of_ne (Int.fract_nonneg _) fun w =>
    h.inv.ne_int ⌊α⁻¹⌋ (sub_eq_zero.mp w.symm)
  have m := (padded_bounds y (Int.fract_lt_one _) (zero_le_one.trans d)).1
  obtain ⟨W,G,n,g⟩ := u V F α _ (d.trans m) f
  exact ⟨W,s,n,j,m,G,g⟩

theorem threshold_of_induction (e : 0 < ε) (u : CanInduce ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ θ, IsHerman θ → ∀ V,
      AtWidth θ V R ↔ RotationConjugate V (alpha θ 0) := by
  obtain ⟨_,p,b⟩ := single_of_induction e u
  exact wide_criterion p padded_margin b

end Herman
end
end ANNS.ChapterIII.Dynamics
