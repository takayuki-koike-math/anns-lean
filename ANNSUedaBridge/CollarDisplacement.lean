module

public import ANNSUedaBridge.CollarRepresentatives

/-! # ANNS III.3.12. Single-valued exponential of the displacement. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}


def displacement (A : ℝ) (F J : ℂ → ℂ) (v : ℂ) := deck A (slide A F J v-v)
def multiplier (A : ℝ) (F J : ℂ → ℂ) := displacement A F J ∘ representative A

theorem Collar.displacement_eq (d : Collar A F J) (hp : Periodic F 1) (e : Allowed A v) :
    multiplier A F J (deck A v) = deck A (slide A F J v-v) := by
  apply deck_descent d.long e.1 e.2.1 (H := displacement A F J)
  intro z hx hi hv
  have hy : 3 < |z.im| := by
    rw [hi]
    rcases e.2.2 with t|⟨a,b⟩
    · exact t
    obtain ⟨hl,hr⟩ := abs_lt.mp hx
    rcases hv with rfl|rfl
    · linarith
    · rw [add_re,ofReal_re] at b
      linarith
  rw [displacement,displacement,d.slide_shift hp hx hy,add_sub_add_right_eq_sub]

theorem Collar.displacement_regular (d : Collar A F J) (hp : Periodic F 1) (e : Allowed A v) :
    DifferentiableAt ℂ (multiplier A F J) (deck A v) := by
  have h : DifferentiableAt ℂ (displacement A F J) v :=
    (deck_deriv _ _).differentiableAt.comp v
      ((d.slide_regular hp e).sub differentiableAt_id)
  apply analytic_factor (zero_lt_one.trans_le d.long) _ h
  filter_upwards [(allowed_open A).mem_nhds e] with w hw
  exact d.displacement_eq hp hw

theorem Collar.displacement_limit (d : Collar A F J) :
    Tendsto (multiplier A F J) (𝓝[≠] (0:ℂ)) (𝓝 (deck A (-1))) := by
  have h : Tendsto (representative A) (𝓝[≠] (0:ℂ)) topEnd :=
    representative_top (zero_lt_one.trans_le d.long)
      (show Tendsto id (𝓝[≠] (0:ℂ)) (𝓝 0) from nhdsWithin_le_nhds) self_mem_nhdsWithin
  have e : ∀ᶠ w in 𝓝[≠] (0:ℂ), Allowed A (representative A w) := by
    filter_upwards [self_mem_nhdsWithin,(im_limit.comp h).eventually (eventually_ge_atTop 4)]
      with w hw hi
    obtain ⟨a,b,_⟩ := representative_spec (zero_lt_one.trans_le d.long) (show w ≠ 0 from hw)
    rw [comp_apply] at hi
    exact ⟨by linarith,by linarith,.inl (lt_abs.mpr (.inl (by linarith)))⟩
  exact (deck_deriv A _).continuousAt.tendsto.comp (d.slide_limit h e)

end Renormalization
end
end ANNS.ChapterIII.Dynamics
