module

public import ANNSUedaBridge.WeldingTwoCharts

/-! # ANNS III.3.11. Univalence excludes critical points by the Böttcher coordinate of III.3.8. -/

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

theorem power_not_injective {k : ℕ} (d : 2 ≤ k) (h : U ∈ 𝓝 (0:ℂ)) :
    ¬ InjOn (fun z : ℂ => z^k) U := by
  intro w
  obtain ⟨v,i,j⟩ : ∃ v : ℂ, v^k = 1 ∧ v ≠ 1 := by
    have q := Complex.isPrimitiveRoot_exp k (by omega)
    exact ⟨_,q.pow_eq_one,q.ne_one d⟩
  have t : Tendsto (fun z : ℂ => v*z) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Pi.mul_apply,mul_zero] using!
      ((continuous_const.mul continuous_id : Continuous (fun z : ℂ => v*z)).continuousWithinAt
        (x:=0) (s:={(0:ℂ)}ᶜ)).tendsto
  have m : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ U := mem_nhdsWithin_of_mem_nhds h
  have r : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 := self_mem_nhdsWithin
  obtain ⟨z,hz,a,b⟩ := (r.and (m.and (t.eventually h))).exists
  have e : v*z = z := w b a (by simp only [mul_pow,i,one_mul])
  exact j (mul_right_cancel₀ hz (e.trans (one_mul z).symm))

theorem noncritical_zero (h : Fixed f) (u : U ∈ 𝓝 (0:ℂ)) (p : InjOn f U) :
    deriv f 0 ≠ 0 := by
  intro e
  obtain ⟨d,a,b,hd,_,_,q⟩ := superattracting_normal_form h e
  have v : ∀ᶠ z in 𝓝 0, f z ∈ b.e.source := h.analytic.continuousAt.eventually
    (b.e.open_source.mem_nhds (by rw [h.zero]; exact b.zero))
  let s := {z | z ∈ U ∧ f z ∈ b.e.source ∧ b.e (f z) = b.e z ^ d}
  have hs : s ∈ 𝓝 0 := inter_mem u (inter_mem v q.equation)
  have t := b.e.image_mem_nhds b.zero hs
  rw [b.fixed] at t
  apply power_not_injective hd t
  rintro _ ⟨x,⟨hx,vx,ex⟩,rfl⟩ _ ⟨y,⟨hy,vy,ey⟩,rfl⟩ a
  exact congrArg b.e (p hx hy (b.e.injOn vx vy (ex.trans (a.trans ey.symm))))

end Welding
end
end ANNS.ChapterIII.Dynamics
