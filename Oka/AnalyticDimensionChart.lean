module

public import Oka.AnalyticDimensionUnion
public import Oka.FiniteAlgebra

/-! The dimension of a regular chart equals the dimension of the base. A finite dominant parametrization has the same dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Second FiniteMap Third HolGerm
variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}

variable {σ : B → V}

theorem dimension_of_inverse (h : AnalyticAt ℂ π a) (h0 : π a = 0)
    (k : AnalyticAt ℂ σ 0) (k0 : σ 0 = a)
    (l : ∀ᶠ z in 𝓝 a, z ∈ Z → σ (π z) = z)
    (r : ∀ᶠ b in 𝓝 (0 : B), σ b ∈ Z ∧ π (σ b) = b) :
    dim Z a = ringKrullDim (HolGerm B) := by
  let u := (Third.residue Z a).comp (Third.baseChange π h0 h)
  have t : Function.Injective u := by
    intro x y e
    have v := k.continuousAt.tendsto
    rw [k0] at v
    have w : ∀ᶠ z in 𝓝 a, z ∈ Z → x.representative (π z) = y.representative (π z) :=
      (residue_eq (x.representative_analytic.comp_of_eq h h0)
        (y.representative_analytic.comp_of_eq h h0)).mp e
    apply Subtype.ext
    rw [← x.representative_germ,← y.representative_germ]
    apply Germ.coe_eq.mpr
    filter_upwards [v.eventually w,r] with b hb hr
    simpa only [hr.2] using hb hr.1
  have s : Function.Surjective u := by
    intro x
    obtain ⟨f,hf,rfl⟩ := residue_surj x
    let g := ofFun (f ∘ σ) (hf.comp_of_eq k k0)
    refine ⟨g,(residue_eq (g.representative_analytic.comp_of_eq h h0) hf).mpr ?_⟩
    have v := h.continuousAt.tendsto
    rw [h0] at v
    have w : g.representative =ᶠ[𝓝 0] f ∘ σ := Germ.coe_eq.mp (representative_germ g)
    filter_upwards [v.eventually w,l] with z hz hz' hZ
    exact hz.trans (congrArg f (hz' hZ))
  exact ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective u ⟨t,s⟩).symm

theorem dimension_chart (h : AnalyticAt ℂ π a)
    (k : AnalyticAt ℂ σ (π a)) (ha : a ∈ Z)
    (l : ∀ᶠ z in 𝓝 a, z ∈ Z → σ (π z) = z)
    (r : ∀ᶠ b in 𝓝 (π a), σ b ∈ Z ∧ π (σ b) = b) :
    dim Z a = ringKrullDim (HolGerm B) := by
  have c : AnalyticAt ℂ (fun b => b + π a) 0 := analyticAt_id.add analyticAt_const
  apply dimension_of_inverse (π := fun z => π z - π a) (σ := fun b => σ (b + π a))
    (h.sub analyticAt_const) (sub_self _)
    (k.comp_of_eq c (zero_add _)) (by rw [zero_add]; exact l.self_of_nhds ha)
  · simpa only [sub_add_cancel] using l
  · have t := c.continuousAt.tendsto
    rw [show (0 : B) + π a = π a from zero_add _] at t
    filter_upwards [t.eventually r] with b hb
    exact ⟨hb.1,by rw [hb.2,add_sub_cancel_right]⟩

theorem dimension_dominant [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]
    (h : Dominant π Z a) :
    dim Z a = ringKrullDim (HolGerm B) :=
  finite_dimension h.induced h.injective h.module_finite
end Oka.Grauert.AnalyticDimension
