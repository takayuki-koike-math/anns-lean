module

public import ANNSUedaBridge.SchwarzianJets

/-! # ANNS III.3.13. Germ identities and the Schwarzian of a rotation. -/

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

namespace Schwarzian
variable {f g h u v : ℂ → ℂ} {x z μ : ℂ} {n : ℕ}

theorem congr (e : f =ᶠ[𝓝 x] g) : S f =ᶠ[𝓝 x] S g := by
  filter_upwards [e.deriv,e.deriv.deriv,e.deriv.deriv.deriv] with z p q r
  rw [S,S,A,A,p,q,r]

def R (μ z : ℂ) : ℂ := μ*z

@[simp] theorem rot_zero : R μ 0 = 0 := mul_zero _

@[simp] theorem rot_first : deriv (R μ) x = μ :=
  ((hasDerivAt_id' x).const_mul μ).deriv.trans (mul_one _)

@[simp] theorem rot_second : deriv (deriv (R μ)) x = 0 := by
  have t : deriv (R μ) = fun _ => μ := funext fun _ => rot_first
  rw [t,deriv_const']

@[simp] theorem rot_schwarzian : S (R μ) x = 0 := by
  have t : deriv (deriv (R μ)) = fun _ => (0:ℂ) := funext fun _ => rot_second
  simp [S,A,t]

theorem rot_regular (u : μ ≠ 0) : Regular (R μ) x :=
  ⟨analyticAt_const.mul analyticAt_id,rot_first ▸ u⟩

/-- Does not require an explicit formula for the inverse germ. -/
theorem inverse (p : Regular f (g x)) (q : Regular g x)
    (h : f ∘ g =ᶠ[𝓝 x] id) :
    S g x = -(S f (g x) * deriv g x ^ 2) := by
  have e : S (f ∘ g) x = 0 :=
    (congr (h.trans (show id =ᶠ[𝓝 x] R 1 from Eventually.of_forall fun y => (one_mul y).symm))).self_of_nhds.trans rot_schwarzian
  rw [chain p q] at e
  exact eq_neg_of_add_eq_zero_right e

end Schwarzian
end
end ANNS.ChapterIII.Dynamics
