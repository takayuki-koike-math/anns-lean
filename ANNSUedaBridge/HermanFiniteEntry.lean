module

public import ANNSUedaBridge.HermanFiniteStart

/-! # ANNS III.3.11. Sufficiently wide entry once, without an infinite renormalization sequence. -/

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

def AtWidth (θ : ℝ) (V : CircleDeg1Liftˣ) (R : ℝ) : Prop :=
  ∃ (n : ℕ) (W : CircleDeg1Liftˣ) (F : ℂ → ℂ) (r : ℝ),
    Reached θ V n W ∧ R ≤ r ∧ Wide W F (alpha θ n) r

theorem ready_of_wide (v : Wide V F θ r) (u : 0 < s) (l : s ≤ d θ s)
    (k : d θ s ≤ r) : Ready d θ s V :=
  ⟨l,F,u.trans_le l,fun _ h => v.hol _ (band_mono k h),v.inj.mono (band_mono k),v.real,v.number⟩

def Margin (d : ℝ → ℝ → ℝ) : Prop :=
  ∀ r, 0 < r → ∃ M, r ≤ M ∧ ∀ α : ℝ, 0 < α → α < 1 → r ≤ d α r ∧ d α r ≤ M

theorem wide_entry (p : 1 ≤ C) (q : Margin d)
    (b : ∀ θ : ℝ, Irrational θ → 0 < θ → θ < 1 → SingleStep d B C θ) :
    ∃ R : ℝ, 0 < R ∧ ∀ θ, IsHerman θ → ∀ V, AtWidth θ V R →
      RotationConjugate V (alpha θ 0) := by
  obtain ⟨r,e,h⟩ := uniform_width p b
  obtain ⟨M,l,f⟩ := q r e
  refine ⟨M,e.trans_le l,?_⟩
  rintro θ hθ U ⟨n,X,G,t,a,v,g⟩
  obtain ⟨o,w⟩ := f _ (alpha_pos hθ.1 n) (alpha_lt _ _)
  exact (a.conjugate hθ.1).mp (h θ hθ n X r le_rfl (ready_of_wide g e o (w.trans v)))

end Herman
end
end ANNS.ChapterIII.Dynamics
