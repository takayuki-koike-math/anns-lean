module

public import ANNSUeda.ChapterV.UnderlyingReal

/-! # ANNS V.4.6. Smooth local weights for the norm of the canonical section. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.ChapterIV.SmoothCurve
open Ueda
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
  {p : Z} {J : Type} {Ω : Set X} {A : System Z J Ω}

/-- Expression in every local frame of the divisor. The positive factor
is smooth on a whole neighborhood, including points of the curve. -/
def MetricRadius (Z : Set X) (r : X → ℝ) : Prop :=
  (∀ p : Z,Nonempty (Equation Z p)) ∧
  ∀ (p : Z) (D : Equation Z p),∃ b : X → ℝ,
    ∀ᶠ x in 𝓝 p.val,SmoothAt b x ∧ 0 < b x ∧ r x = b x * radial D x

theorem MetricRadius.radius (h : MetricRadius Z r) : Radius Z r := by
  intro p
  obtain ⟨D⟩ := h.1 p
  obtain ⟨b,hb⟩ := h.2 p D
  obtain ⟨hs,hp,_⟩ := hb.self_of_nhds
  refine ⟨D,ComparableAt.mono ?_ nhdsWithin_le_nhds⟩
  refine ComparableAt.of_bounds (half_pos hp) (add_pos hp zero_lt_one) ?_
  filter_upwards [hb,hs.continuousAt.eventually (lt_mem_nhds (half_lt_self hp)),
    hs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))] with x hx hlo hhi
  rw [hx.2.2]
  exact ⟨norm_nonneg _,mul_le_mul_of_nonneg_right (le_of_lt hlo) (norm_nonneg _),
    mul_le_mul_of_nonneg_right (le_of_lt hhi) (norm_nonneg _)⟩

theorem MetricRadius.zero (h : MetricRadius Z r) (p : Z) : r p.val = 0 := by
  obtain ⟨D⟩ := h.1 p
  obtain ⟨b,hb⟩ := h.2 p D
  rw [hb.self_of_nhds.2.2,radial,D.vanishes _ ⟨p.property,D.point_mem⟩,norm_zero,mul_zero]

theorem MetricRadius.smooth (h : MetricRadius Z r) :
    ∀ᶠ x in punctured Z,SmoothAt r x := by
  apply eventually_punctured_iff.mpr
  intro p hp
  obtain ⟨D⟩ := h.1 ⟨p,hp⟩
  obtain ⟨b,hb⟩ := h.2 _ D
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_eventually_nhds.mpr hb,D.isOpen.mem_nhds D.point_mem] with y hy hD hn
  have hf := norm_smooth (D.holomorphic.contMDiffAt (D.isOpen.mem_nhds hD))
    (fun hz => hn ((D.zero_iff y hD).mp hz))
  exact (hy.self_of_nhds.1.mul hf).congr_of_eventuallyEq (hy.mono fun _ hx => hx.2.2)

variable [T2Space X]

theorem local_coefficient {q : Z} (D : Equation Z p) (E : Equation Z q)
    (b : SmoothBumpFunction 𝓘(ℝ, ℂ × ℂ) p.val) (h : tsupport (⇑b) ⊆ D.domain) :
    ∃ c : X → ℝ,∀ᶠ x in 𝓝 q.val,
      SmoothAt c x ∧ 0 ≤ c x ∧ (0 < b x → 0 < c x) ∧ b x * radial D x = c x * radial E x := by
  let _ := underlying_real X
  by_cases hq : q.val ∈ D.domain
  · let D' : Equation Z q :=
      ⟨D.domain,D.isOpen,hq,D.func,D.holomorphic,D.zero_iff,D.generates⟩
    obtain ⟨f,hf⟩ := equation_unit D' E
    refine ⟨fun x => b x * ‖f x‖,?_⟩
    filter_upwards [hf] with x hx
    refine ⟨b.contMDiffAt.mul (norm_smooth hx.1 hx.2.1),mul_nonneg b.nonneg (norm_nonneg _),
      fun hpos => mul_pos hpos (norm_pos_iff.mpr hx.2.1),?_⟩
    change b x * ‖D'.func x‖ = b x * ‖f x‖ * ‖E.func x‖
    rw [hx.2.2,norm_mul,mul_assoc]
  have he := notMem_tsupport_iff_eventuallyEq.mp (fun hx => hq (h hx))
  refine ⟨fun _ => 0,?_⟩
  filter_upwards [he] with x hx
  change b x = 0 at hx
  refine ⟨contMDiffAt_const,le_rfl,fun hp => (hp.ne' hx).elim,?_⟩
  rw [hx,zero_mul,zero_mul]

end
end ANNS.ChapterV
