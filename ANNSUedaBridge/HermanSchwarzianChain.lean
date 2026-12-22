module

public import ANNSUedaBridge.HermanSchwarzianDerivative

/-! # ANNS III.3.11. Two composition laws. -/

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
variable {f g : ℝ → ℝ} {K : ℝ}
theorem nonlinearity_comp (p : PositiveAnalytic f) (q : PositiveAnalytic g) :
    nonlinearity (f ∘ g) =
      fun x => nonlinearity f (g x) * deriv g x + nonlinearity g x := by
  have e : deriv (f ∘ g) = fun x => deriv f (g x) * deriv g x :=
    funext fun x => deriv_comp x (p.diff _) (q.diff _)
  funext x
  have a := (p.hol (g x)).deriv.differentiableAt.hasDerivAt
  have l := (a.comp x (q.diff x).hasDerivAt).mul (q.hol x).deriv.differentiableAt.hasDerivAt
  have r : deriv (fun w => deriv f (g w)*deriv g w) x = _ := l.deriv
  rw [nonlinearity,e,r]
  simp only [comp_apply,nonlinearity]
  have i := (p.pos (g x)).ne'
  have j := (q.pos x).ne'
  field_simp

theorem schwarzian_comp (p : PositiveAnalytic f) (q : PositiveAnalytic g) (x : ℝ) :
    schwarzian (f ∘ g) x = schwarzian f (g x) * (deriv g x)^2 + schwarzian g x := by
  have h := ((p.reg (g x)).differentiableAt.hasDerivAt.comp x (q.diff x).hasDerivAt).mul
    (q.hol x).deriv.differentiableAt.hasDerivAt
  have e := h.add (q.reg x).differentiableAt.hasDerivAt
  rw [schwarzian,nonlinearity_comp p q]
  have eq : deriv (fun t => nonlinearity f (g t) * deriv g t + nonlinearity g t) x = _ :=
    e.deriv
  rw [eq,q.second]
  simp only [schwarzian,comp_apply]
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
