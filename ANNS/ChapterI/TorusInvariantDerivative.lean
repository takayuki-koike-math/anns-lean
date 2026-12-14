module

public import ANNS.ChapterI.TorusSmoothConvolution
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # I.8.38(iii): the Haar integral of an actual translation derivative is zero

The derivative is specified along the actual quotient translations. Compactness
gives domination, and differentiating Haar invariance proves the identity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology

namespace ANNS.TorusL2
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem integral_translation (n : ℕ) (f : Torus n → ℂ) (a : Torus n) :
    (∫ x,f (x+a) ∂haar n)=∫ x,f x ∂haar n := by
  simpa only [add_comm] using integral_add_left_eq_self f a

theorem integral_flow_derivative_zero {n : ℕ} (f g : C(Torus n,ℂ))
    (v : Fin n → ℝ)
    (hd : ∀ x t,HasDerivAt (fun s : ℝ ↦ f (x+quotientMap n (s • v)))
      (g (x+quotientMap n (t • v))) t) :
    (∫ x,g x ∂haar n)=0 := by
  have hi : Integrable (fun x ↦ f (x+quotientMap n ((0 : ℝ) • v))) (haar n) := by
    simp only [zero_smul,quotientMap_zero,add_zero]
    exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : ∀ t : ℝ,AEStronglyMeasurable
      (fun x ↦ f (x+quotientMap n (t • v))) (haar n) := by
    intro t
    exact (f.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hg : AEStronglyMeasurable
      (fun x ↦ g (x+quotientMap n ((0 : ℝ) • v))) (haar n) := by
    simpa only [zero_smul,quotientMap_zero,add_zero] using g.continuous.aestronglyMeasurable (μ := haar n)
  have hdint := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := haar n) (F := fun t x ↦ f (x+quotientMap n (t • v)))
    (F' := fun t x ↦ g (x+quotientMap n (t • v)))
    (bound := fun _ ↦ ‖g‖) (x₀ := (0 : ℝ)) (s := univ)
    (Filter.univ_mem) (Eventually.of_forall hm) hi hg
    (Eventually.of_forall (fun x t _ ↦ g.norm_coe_le_norm (x+quotientMap n (t • v))))
    (integrable_const _) (Eventually.of_forall (fun x t _ ↦ hd x t))
  have he : (fun t : ℝ ↦ ∫ x,f (x+quotientMap n (t • v)) ∂haar n)=
      fun _ ↦ ∫ x,f x ∂haar n := funext (fun t ↦ integral_translation n f _)
  rw [he] at hdint
  have hh := hdint.2.unique (hasDerivAt_const (0 : ℝ) (∫ x,f x ∂haar n))
  simpa only [zero_smul,quotientMap_zero,add_zero] using hh

end ANNS.TorusL2
