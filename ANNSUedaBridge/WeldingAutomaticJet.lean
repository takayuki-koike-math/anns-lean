module

public import ANNSUedaBridge.WeldingNonzero

/-! # ANNS III.3.11. Boundary jets need no extra hypotheses. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

theorem CR₂_hol (b : DifferentiableAt ℂ F z) : CR₂ F z = 0 := by
  rw [CR₂,(b.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  change (1:ℂ) * deriv F z + I * (I * deriv F z) = 0
  rw [← mul_assoc,Complex.I_mul_I];ring

theorem edge_complex (p : JordanDisk f) (q : Biholomorphic g h ocean (filled f)ᶜ)
    (m : x ∈ edge f) (c : ContDiffAt ℝ 1 F x)
    (e : F =ᶠ[𝓝[(filled f)ᶜ] x] h) : HasDerivAt F (fderiv ℝ F x 1) x := by
  apply CR₂_deriv (c.differentiableAt one_ne_zero)
  have l := c.continuousAt_fderiv one_ne_zero
  have w : ContinuousAt (CR₂ F) x := (l.clm_apply continuousAt_const).add
    (continuousAt_const.mul (l.clm_apply continuousAt_const))
  have s : x ∈ closure (filled f)ᶜ := by rw [p.outer_close]; exact p.exclude m
  have := mem_closure_iff_nhdsWithin_neBot.mp s
  apply tendsto_nhds_unique (w.tendsto.mono_left (nhdsWithin_le_nhds (s:=(filled f)ᶜ)))
  refine tendsto_const_nhds.congr' ?_
  have t := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp e)
  filter_upwards [self_mem_nhdsWithin,t.filter_mono nhdsWithin_le_nhds] with y hy i
  have v : F =ᶠ[𝓝 y] h := by
    filter_upwards [q.target.mem_nhds hy,i] with w hw a
    exact a hw
  exact (CR₂_hol ((q.backward _ hy).differentiableAt.congr_of_eventuallyEq v)).symm

def ExtendsFrom (U : Set ℂ) (h : ℂ → ℂ) (x : ℂ) : Prop :=
  ∀ n : ℕ, ∃ F : ℂ → ℂ, ContDiffAt ℝ (n+1:ℕ) F x ∧ F =ᶠ[𝓝[U] x] h

theorem conformal_of_extends (p : JordanDisk f) (q : Biholomorphic g h ocean (filled f)ᶜ)
    (m : x ∈ edge f) (t : ExtendsFrom (filled f)ᶜ h x) : ConformalUpTo h (filled f)ᶜ x := by
  intro n
  obtain ⟨F,c,e⟩ := t n
  have v := edge_complex p q m (c.of_le (by simp)) e
  exact ⟨_,_,edge_nonzero p q m v e,c,v,e⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
