module

public import ANNS.ChapterIII.TriplePotentials

/-! # ANNS III.2.92. The two continuous plurisubharmonic extensions of opposite traces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.TriplePoint

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical


open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic Strict

variable {z x y v : H 2} {t r δ : ℝ}

theorem ambient_signs :
    ∃ F G : H 2 → ℝ, Continuous F ∧ Continuous G ∧ Psh univ (Plane.ofReal F) ∧
      Psh univ (Plane.ofReal G) ∧ ∀ z, poly z = 0 → F z = traceFn z ∧ G z = -traceFn z := by
  obtain ⟨d,hd,h⟩ := potential_psh
  let s := d / 2
  have hs : 0 < s := half_pos hd
  let A := fun t z ↦ s⁻¹ * potential t z
  have hc (t) : Continuous (A t) :=
    continuous_const.mul (barrier_cont.add (continuous_const.mul trace_cont))
  have hp (t : ℝ) (ht : |t| < d) : Psh univ (Plane.ofReal (A t)) :=
    (h t ht).scale_pos (inv_pos.mpr hs) isOpen_univ
  have h' : |s| < d := (abs_of_pos hs).trans_lt (half_lt_self hd)
  refine ⟨A s,A (-s),hc _,hc _,hp _ h',hp _ (by rwa [abs_neg]),fun z hz ↦ ?_⟩
  simp [A,potential_apply,barrier_vanish hz,inv_mul_cancel_left₀ hs.ne']

theorem slope {f : H 2 → ℝ} (hd : DifferentiableAt ℝ f 0)
    (he : ∀ᶠ z in 𝓝 (0 : H 2), poly z = 0 → traceFn z = f z)
    (hv : poly v = 0) : fderiv ℝ f 0 v = traceFn v := by
  let γ := fun a : ℝ ↦ a • v
  have hγ : HasDerivAt γ v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have h₀ : γ 0 = 0 := zero_smul _ _
  have h : (f ∘ γ) =ᶠ[𝓝 0] (fun a : ℝ ↦ a * traceFn v) := by
    have ht := hγ.continuousAt.tendsto
    rw [h₀] at ht
    filter_upwards [ht.eventually he] with a ha
    have heq : γ a = (a:ℂ) • v := (Complex.coe_smul a v).symm
    rw [Function.comp_apply,← ha (by rw [heq,poly_smul,hv,mul_zero]),heq,trace_smul]
  have ha : DifferentiableAt ℝ f (γ 0) := by rwa [h₀]
  have hh := ha.hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  rw [h₀] at hh
  exact hh.unique (((hasDerivAt_id' (0:ℝ)).mul_const (traceFn v) |>.congr_of_eventuallyEq h)
    |>.congr_deriv (one_mul _))

end ANNS.ChapterIII.Plurisubharmonic.TriplePoint
