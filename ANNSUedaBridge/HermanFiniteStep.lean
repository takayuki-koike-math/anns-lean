module

public import ANNSUedaBridge.HermanReverseFormula

/-! # ANNS III.3.11. One geometric step with an optional extra strip margin. -/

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
variable {d : ℝ → ℝ → ℝ}

/-- The function d can reserve extra width for the next change of
coordinate. Only the parameter r is used for arithmetic estimates. -/
def Ready (d : ℝ → ℝ → ℝ) (θ r : ℝ) (V : CircleDeg1Liftˣ) : Prop :=
  r ≤ d θ r ∧ ∃ F, Wide V F θ (d θ r)

/-- The geometric input is local to a single map, not an entire
sequence of renormalizations. -/
def NextWidth (d : ℝ → ℝ → ℝ) (C θ r : ℝ) (V : CircleDeg1Liftˣ) : Prop :=
  ∃ (W : CircleDeg1Liftˣ) (s : ℝ), ForwardStep V W θ ∧
    Growth C (Real.log θ⁻¹) r s ∧ Ready d (Int.fract θ⁻¹) s W

def SingleStep (d : ℝ → ℝ → ℝ) (B C θ : ℝ) : Prop :=
  ∀ (V : CircleDeg1Liftˣ) (r : ℝ), B ≤ r → Ready d θ r V → NextWidth d C θ r V

theorem Ready.number (u : Ready d θ r V) :
    (V:CircleDeg1Lift).translationNumber = θ := by
  obtain ⟨_,_,e⟩ := u
  exact e.number

theorem Ready.conjugate (u : Ready d θ r V) (h : Irrational θ) (b : IsBrjuno θ)
    (l : 664000 * (1+phi θ) ≤ r) : RotationConjugate V θ := by
  obtain ⟨a,_,e⟩ := u
  exact e.rotation_conjugate h b ((threshold_linear h).trans (l.trans a))

theorem NextWidth.next (a : NextWidth d C (alpha θ i) r V) (h : Irrational θ) :
    ∃ (W : CircleDeg1Liftˣ) (s : ℝ), (RotationConjugate W (alpha θ (i+1)) ↔
      RotationConjugate V (alpha θ i)) ∧ Growth C (cost θ i) r s ∧
      Ready d (alpha θ (i+1)) s W := by
  obtain ⟨W,s,q,t,b⟩ := a
  exact ⟨W,s,q.conjugate h,t,by rwa [alpha_succ]⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
