module

public import Oka.NormalizeCuspDescent
public import Oka.NormalizeConductorComparison

/-! The conductor upstairs consists of germs vanishing to order at least two. Its contraction is the maximal ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Polynomial HolGerm Third


namespace Cuspidal

theorem parameter_representative (x : weakRing) :
    ∃ (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0), Cusp.parametrization.pullEquiv x = ofFun f hf :=
  ⟨_,(Cusp.parametrization.pullEquiv x).representative_analytic,
    Subtype.ext (representative_germ _).symm⟩

theorem upper_derivative {x : weakRing} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (e : Cusp.parametrization.pullEquiv x = ofFun f hf) :
    x ∈ Conductor.upper regularRing weakRing ↔ f 0 = 0 ∧ HasDerivAt f 0 0 := by
  constructor
  · intro h
    have t := (regular_germ hf e).mp (Conductor.upper_range _ _ h)
    have u := (Conductor.upper_iff _ _ x).mp h (weakClass Cusp.weak_ratio)
    have m : Cusp.parametrization.pullEquiv (x * weakClass Cusp.weak_ratio) =
        ofFun (f * id) (hf.mul analyticAt_id) := by
      rw [map_mul,e,Cusp.weak_ratio_value]
      rfl
    have z := (regular_germ _ m).mp u
    exact ⟨by simpa using (t.mul (hasDerivAt_id (0 : ℂ))).unique z,t⟩
  rintro ⟨h,t⟩
  rw [Conductor.upper_iff]
  intro y
  obtain ⟨g,hg,k⟩ := parameter_representative y
  have m : Cusp.parametrization.pullEquiv (x * y) = ofFun (f * g) (hf.mul hg) := by
    rw [map_mul,e,k]
    rfl
  exact (regular_germ _ m).mpr (by
    simpa only [h,zero_mul,add_zero] using t.mul hg.differentiableAt.hasDerivAt)

def atZero : regularRing →+* ℂ :=
  value.comp (Cusp.parametrization.pullEquiv.toRingHom.comp (algebraMap regularRing weakRing))

theorem lower_ker : Conductor.lower regularRing weakRing = RingHom.ker atZero := by
  ext r
  obtain ⟨f,hf,e⟩ := parameter_representative (algebraMap regularRing weakRing r)
  have h := (regular_germ hf e).mp (Set.mem_range_self r)
  have v : atZero r = f 0 := (congrArg value e).trans (value_ofFun _ _)
  change (algebraMap regularRing weakRing r ∈ Conductor.upper regularRing weakRing) ↔ _
  rw [upper_derivative hf e,and_iff_left h,RingHom.mem_ker,v]

theorem atZero_surjective : Function.Surjective atZero := by
  intro b
  let f : ℂ × ℂ → ℂ := fun _ => b
  have h : AnalyticAt ℂ f 0 := analyticAt_const
  refine ⟨residue _ 0 (germAt f 0 h),?_⟩
  exact (congrArg value (Cusp.parametrization.regular_value h)).trans (value_ofFun _ _)

theorem lower_maximal : (Conductor.lower regularRing weakRing).IsMaximal := by
  rw [lower_ker]
  exact RingHom.ker_isMaximal_of_surjective _ atZero_surjective

end Cuspidal
end Oka.Grauert.Normalize
