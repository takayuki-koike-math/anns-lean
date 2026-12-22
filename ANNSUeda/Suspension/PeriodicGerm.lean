module

public import ANNSUeda.Suspension.PeriodTransport

/-! # ANNS IV.7. Nonperiodic holonomy with a root-of-unity multiplier forces positive finite Ueda type. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


namespace Germ

variable (G : Germ)

def Periodic : Prop := ∃ n : ℕ,0 < n ∧ ((G.e : ℂ → ℂ)^[n]) =ᶠ[𝓝 0] id

def Linearizable : Prop := ∃ h : Germ, h.multiplier = 1 ∧
  ∀ᶠ w in 𝓝 (0:ℂ), h.e (G.e w) = G.multiplier * h.e w

theorem tendsto : Tendsto G.e (𝓝 0) (𝓝 0) := by
  simpa only [G.fixed] using (G.e.continuousAt G.zero).tendsto

theorem iterate_tendsto (m : ℕ) : Tendsto ((G.e : ℂ → ℂ)^[m]) (𝓝 0) (𝓝 0) := by
  induction m with
  | zero => exact tendsto_id
  | succ m ih =>
    rw [Function.iterate_succ']
    exact G.tendsto.comp ih

theorem iterate_eq {h : Germ}
    (hc : ∀ᶠ w in 𝓝 (0:ℂ), h.e (G.e w) = G.multiplier * h.e w) (m : ℕ) :
    ∀ᶠ w in 𝓝 (0:ℂ), h.e (((G.e : ℂ → ℂ)^[m]) w) = G.multiplier ^ m * h.e w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ']
    filter_upwards [ih,(G.iterate_tendsto m).eventually hc] with w hw he
    rw [comp_apply,he,hw,pow_succ',mul_assoc]

theorem iterate_id (hl : G.Linearizable) {m : ℕ} (hm : G.multiplier ^ m = 1) :
    ((G.e : ℂ → ℂ)^[m]) =ᶠ[𝓝 0] id := by
  obtain ⟨h,_,hc⟩ := hl
  have hv := h.e.open_source.mem_nhds h.zero
  have ht : ∀ᶠ w in 𝓝 (0:ℂ), ((G.e : ℂ → ℂ)^[m]) w ∈ h.e.source := G.iterate_tendsto m hv
  filter_upwards [G.iterate_eq hc m,hv,ht]
    with w he hw hw'
  rw [hm,one_mul] at he
  exact h.e.injOn hw' hw he

end Germ
open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open SmoothCurve

theorem linearizable_of_linearizes (hu : ‖S.μ‖ = 1) (h : (S.system hu).Linearizes) :
    S.germ.Linearizable := by
  obtain ⟨L⟩ := S.lift_solution h
  obtain ⟨g,hg⟩ := Germ.represents L.average_regular L.average_zero
    (L.average_jet.deriv.trans_ne one_ne_zero)
  refine ⟨g,?_,?_⟩
  · rw [Germ.multiplier,hg,L.average_jet.deriv]
  · rw [hg]
    exact L.conjugacy

theorem finite_type_of_iterate {m : ℕ} (hm : 0 < m) (h : S.μ ^ m = 1)
    (hn : ¬ ((S.f : ℂ → ℂ)^[m]) =ᶠ[𝓝 0] id) :
    ∃! n, FiniteType S.center n := by
  obtain ⟨n,hf⟩ := (S.finite_iff_no_linear hm h).mpr fun hl =>
    hn (S.germ.iterate_id (S.linearizable_of_linearizes _ hl) h)
  exact ⟨n,hf,fun _ hq => hq.unique hf⟩

theorem finite_type (h : IsOfFinOrder S.μ) (hn : ¬ S.germ.Periodic) :
    ∃! n, FiniteType S.center n := by
  obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact S.finite_type_of_iterate hm he fun e => hn ⟨m,hm,e⟩

end Data

end
end ANNS.ChapterIV.Suspension
