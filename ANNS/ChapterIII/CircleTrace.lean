module

public import ANNS.ChapterIII.CircleUnivalent
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible

/-! # Detecting real analyticity from a holomorphic circle trace

A converse to the extension used in (248). This direction also applies to the
external circle maps once a holomorphic extension is known.
-/

@[expose] public section

open Filter Function Topology Set

namespace ANNS.ChapterIII.Dynamics.Collar

noncomputable section

def proj (t : ℝ) : Circle := Circle.exp (2 * Real.pi * t)

theorem lift_exists (g : Circle ≃ₜ Circle) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ t, proj (f t) = g (proj t) := by
  let h : C(ℝ,AddCircle (1:ℝ)) := ⟨fun x => toTurns g x,
    (toTurns g).continuous.comp (AddCircle.continuous_mk' _)⟩
  obtain ⟨F,⟨_,hF⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    h 0 (turn (h 0)) (coe_turn _)
  refine ⟨F,F.continuous,?_⟩
  intro t
  have ht : (F t : AddCircle (1:ℝ)) = unitCircleEquiv.symm (g (unitCircleEquiv t)) :=
    congrFun hF t
  rw [proj,proj,← unitCircleEquiv_coe,← unitCircleEquiv_coe,ht,unitCircleEquiv.apply_symm_apply]

theorem lift_analytic {g : Circle → Circle} {G : ℂ → ℂ} (he : Extends g G)
    (f : ℝ → ℝ) (hc : Continuous f) (hf : ∀ t, proj (f t) = g (proj t)) (x : ℝ) :
    AnalyticAt ℝ f x := by
  let c := 2 * Real.pi
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by unfold c; positivity)
  let p : ℂ → ℂ := fun w => Complex.exp ((c:ℂ) * w * Complex.I)
  have hp (t : ℝ) : p t = proj t := by
    rw [proj,Circle.coe_exp,Complex.ofReal_mul]
  have hh : AnalyticAt ℂ p x :=
    ((analyticAt_const.mul analyticAt_id).mul analyticAt_const).cexp
  let v := G (proj x)
  have hv : v ≠ 0 := by unfold v; rw [he.agrees]; exact Circle.coe_ne_zero _
  let u (w : ℂ) := G (p w) / v
  have hu : AnalyticAt ℂ u x :=
    ((he.hol (proj x)).comp_of_eq hh (hp x)).div_const
  have hux : u x ∈ Complex.slitPlane := by
    unfold u
    rw [hp,show G (proj x) = v from rfl,div_self hv]
    exact Complex.one_mem_slitPlane
  let C (w : ℂ) := (f x:ℂ) + Complex.log (u w) / ((c:ℂ)*Complex.I)
  have hC : AnalyticAt ℂ C x :=
    analyticAt_const.add ((analyticAt_clog hux).comp (f := u) hu).div_const
  have hD : AnalyticAt ℝ (fun t : ℝ => (C t).re) x :=
    (Complex.reCLM.analyticAt _).comp (f := fun y : ℝ => C y)
      (hC.restrictScalars.comp (f := Complex.ofRealCLM) (Complex.ofRealCLM.analyticAt x))
  apply hD.congr
  have hlim : Tendsto (fun y => c * f y - c * f x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self] using
      (show Continuous (fun y => c * f y - c * f x) from
        (continuous_const.mul hc).sub continuous_const).tendsto x
  filter_upwards [hlim.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)] with t ht
  have hu' : u t = Complex.exp (((c*f t - c*f x : ℝ):ℂ) * Complex.I) := by
    unfold u v
    rw [hp,he.agrees,he.agrees,← hf,← hf,proj,proj,Circle.coe_exp,Circle.coe_exp,
      Complex.ofReal_sub,sub_mul,Complex.exp_sub]
  have hC' : C t = f t := by
    have him : ((((c*f t - c*f x : ℝ):ℂ) * Complex.I)).im = c*f t - c*f x := by simp
    unfold C
    rw [hu',Complex.log_exp (by rw [him]; exact ht.1) (by rw [him]; exact ht.2.le)]
    push_cast
    field_simp
    ring
  rw [hC',Complex.ofReal_re]

end
end ANNS.ChapterIII.Dynamics.Collar
