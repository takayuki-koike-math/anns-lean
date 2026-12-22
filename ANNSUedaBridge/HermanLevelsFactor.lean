module

public import ANNSUedaBridge.HermanLevelsReturn

/-! # ANNS III.3.11. Using the topological coordinates of III.3.3 for a real analytic lift. -/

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
/-- The topological change of variables is a homeomorphism.
No derivative of it or of its inverse is used in the orbit estimates. -/
structure Circuit (V H : CircleDeg1Liftˣ) (θ : ℝ) : Prop where
  irr : Irrational θ
  smooth : SmoothPair V
  step : ∀ x, (H:CircleDeg1Lift) ((V:CircleDeg1Lift) x) = (H:CircleDeg1Lift) x + alpha θ 0

theorem SmoothPair.contDiff (s : SmoothPair V) : ContDiff ℝ 2 (V:CircleDeg1Lift) :=
  contDiff_iff_contDiffAt.mpr fun x => (s.1 x (mem_univ x)).contDiffAt

theorem SmoothPair.circuit (s : SmoothPair V) (h : Irrational θ)
    (e : (V:CircleDeg1Lift).translationNumber = alpha θ 0) :
    ∃ H, Circuit V H θ := by
  obtain ⟨K,_,_,r,b⟩ := real_semiconjugacy (f:=V) (e.symm ▸ irrational h 0)
  rw [e] at b
  have u : StrictMono K := Denjoy.no_collapsed_interval V s.contDiff
    (fun y => (s.2 y (mem_univ y)).differentiableAt) (irrational h _) (alpha_range h) 0
    (by simpa using b)
  obtain ⟨H,rfl⟩ := isUnit_iff_bijective.mpr (show Bijective K from ⟨u.injective,r⟩)
  exact ⟨H,h,s,b⟩

theorem Circuit.lap_formula (c : Circuit V H θ) (n : ℕ) (x : ℝ) :
    (H:CircleDeg1Lift) ((lap V θ n:CircleDeg1Lift) x) =
      (H:CircleDeg1Lift) x + signedError θ n := by
  rw [lap,iterateShift_apply,map_sub_int,Denjoy.factor_iterate c.step]
  unfold signedError err delay turns
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
