module

public import ANNSUedaBridge.WeldingParabola

/-! # ANNS III.3.11. Interior touching discs at arbitrary boundary points. -/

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

theorem JordanDisk.touching (p : JordanDisk f) (hx : x ∈ edge f) :
    ∃ T : ℂ → ℂ, Differentiable ℂ T ∧ T 1 = x ∧ MapsTo T (ball 0 1) (filled f)ᶜ := by
  obtain ⟨φ,d,h⟩ := p.arc hx
  obtain ⟨L,u⟩ := h.straightens 0
  obtain ⟨C,hC,b⟩ := u.cut_parabola p
  obtain ⟨R,hR,e⟩ := Metric.mem_nhds_iff.mp b
  have t : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (((continuous_const.mul continuous_id : Continuous (fun r : ℝ => 2*r)).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  have i : Tendsto (fun r : ℝ => C*(2*r)) (𝓝[>] 0) (𝓝 0) := by simpa using t.const_mul C
  obtain ⟨r,hr,b₁,b₂⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    ((t.eventually (gt_mem_nhds hR)).and (i.eventually (gt_mem_nhds zero_lt_one)))).exists
  refine ⟨fun z => x + d * tangentModel r z,by unfold tangentModel;fun_prop,by simp,?_⟩
  intro z hz
  have hz' := mem_ball_zero_iff.mp hz
  apply e (mem_ball_zero_iff.mpr ((tangent_norm hr hz').trans b₁))
  have w := tangent_height hr hz'
  have v : 0 < (tangentModel r z).im :=
    pos_of_mul_pos_right ((sq_nonneg _).trans_lt w) (by positivity)
  have g := mul_lt_mul_of_pos_left w hC
  rw [← mul_assoc C] at g
  exact g.trans (mul_lt_of_lt_one_left v b₂)

end Welding
end
end ANNS.ChapterIII.Dynamics
