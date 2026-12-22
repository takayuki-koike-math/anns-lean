module

public import ANNS.ChapterIII.PerezCompactum
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # ANNS III.3.18. Perturbing a representative by a rotation -/

@[expose] public section
noncomputable section

open Set Function Filter Metric
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {U : Set ℂ} {f : OpenPartialHomeomorph ℂ ℂ}

/-- Multiply the output by a nonzero constant. The inverse undoes this
multiplication on the input side before applying the chosen inverse. -/
def perturb (f : OpenPartialHomeomorph ℂ ℂ) (c : ℂ) (hc : c ≠ 0) :
    OpenPartialHomeomorph ℂ ℂ :=
  f.trans (Homeomorph.mulLeft₀ c hc).toOpenPartialHomeomorph

theorem perturb_apply (c : ℂ) (hc : c ≠ 0) (x : ℂ) :
    perturb f c hc x = c * f x := rfl

theorem perturb_symm_apply (c : ℂ) (hc : c ≠ 0) (x : ℂ) :
    (perturb f c hc).symm x = f.symm (c⁻¹ * x) := rfl

theorem perturb_deriv (hu : Admissible f U) (c : ℂ) (hc : c ≠ 0) :
    deriv (perturb f c hc) 0 = c * deriv f 0 :=
  (((hu.branches.regular 0 (subset_closure hu.zero)).differentiableAt.hasDerivAt).const_mul c).deriv

/-- A single neighborhood of the inverse multiplier works on all of the
closure. The two original representatives need not have the same domain. -/
theorem inverse_stability (hu : Admissible f U) :
    ∀ᶠ d in 𝓝 (1 : ℂ), ∀ x ∈ closure U,
      d * x ∈ f.target ∧ AnalyticAt ℂ f.symm (d * x) := by
  let V := f.target ∩ {z | AnalyticAt ℂ f.symm z}
  have hV : IsOpen V := f.open_target.inter
    (isOpen_iff_mem_nhds.mpr (fun x hx => (show AnalyticAt ℂ f.symm x from hx).eventually_analyticAt))
  have hb : closure U ⊆ V := fun x hx => ⟨hu.branches.target hx,hu.branches.inverse x hx⟩
  let m (p : ℂ × ℂ) := p.1 * p.2
  have hm : IsOpen (m ⁻¹' V) := hV.preimage (continuous_fst.mul continuous_snd)
  have hs : ({1} : Set ℂ) ×ˢ closure U ⊆ m ⁻¹' V := by
    rintro ⟨d,x⟩ ⟨hd,hx⟩
    change d * x ∈ V
    rw [show d = 1 from hd, one_mul]
    exact hb hx
  obtain ⟨A,B,ho,_,ha,hb',h⟩ := generalized_tube_lemma isCompact_singleton
    hu.bounded.isCompact_closure hm hs
  filter_upwards [ho.mem_nhds (ha (mem_singleton _))] with d hd x hx
  exact h (show (d,x) ∈ A ×ˢ B from ⟨hd,hb' hx⟩)

theorem perturb_admissible (hu : Admissible f U) :
    ∀ᶠ c in 𝓝 (1 : ℂ), ∀ hc : c ≠ 0, Admissible (perturb f c hc) U := by
  have ht : Tendsto (fun c : ℂ => c⁻¹) (𝓝 1) (𝓝 1) := by
    simpa only [inv_one] using (continuousAt_inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)).tendsto
  filter_upwards [ht.eventually (inverse_stability hu)] with c h hc
  refine ⟨hu.isOpen,hu.connected,hu.bounded,hu.zero,hu.jordan,?_⟩
  refine ⟨by rw [perturb_apply,hu.branches.fixed,mul_zero],
    fun _ hx => ⟨hu.branches.source hx,mem_univ _⟩,
    fun x hx => ⟨mem_univ _,(h x hx).1⟩,?_,?_⟩
  · intro x hx
    exact analyticAt_const.mul (hu.branches.regular x hx)
  · intro x hx
    exact (h x hx).2.comp (analyticAt_const.mul analyticAt_id)

/-- Uniform convergence on the whole closure uses only boundedness of
the original image. -/
theorem perturb_uniform (hu : Admissible f U) {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 1)) :
    TendstoUniformlyOn (fun i z => c i * f z) f atTop (closure U) := by
  obtain ⟨C,hC⟩ := hu.bounded.isCompact_closure.exists_bound_of_continuousOn
    (f.continuousOn.mono hu.branches.source)
  have h : Tendsto (fun i => ‖c i - 1‖ * C) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_mul] using (hc.sub_const 1).norm.mul_const C
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with i hi z hz
  rw [dist_comm, dist_eq_norm, ← sub_one_mul, norm_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _)) hi

end ANNS.ChapterIII.Dynamics.Perez