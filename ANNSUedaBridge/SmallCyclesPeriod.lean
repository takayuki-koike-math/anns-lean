module

public import ANNSUedaBridge.SmallCyclesEstimate

/-! # ANNS III.3.14–15, IV.7.4. Excluding bounded minimal periods near zero. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIII.SmallCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterIV.Suspension Polynomial
open Metric
variable {P Q : ℂ[X]} {n m d : ℕ} {μ w : ℂ} {A : ℝ}


theorem avoids_origin {f : ℂ → ℂ} (h0 : f 0 = 0) (hw : w ≠ 0)
    (hp : IsPeriodicPt f n w) (hn : 0 < n) (j : ℕ) : f^[j] w ≠ 0 := by
  intro he
  have ha := hp.iterate_mod_apply j
  rw [← ha] at he
  have hl := Nat.mod_lt j hn
  apply hw
  have ht := congrArg (f^[n - j%n]) he
  rw [← iterate_add_apply,Nat.sub_add_cancel hl.le,hp.eq,
    (show IsFixedPt f 0 from h0).iterate _] at ht
  exact ht

namespace Normalized
variable (h : Normalized P d μ)
include h

theorem isolated (hμ : Aperiodic μ) (hn : 0 < n) :
    ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → ¬ IsPeriodicPt (value P) n v := by
  have he : (reduced P n).eval 0 ≠ 0 := by rw [h.reduced_zero]; exact sub_ne_zero.mpr (hμ n hn)
  filter_upwards [((reduced P n).hasDerivAt 0).continuousAt.eventually_ne he] with v hv hw hp
  have ht := congrArg (Polynomial.eval v) (h.multiply n)
  rw [Polynomial.eval_mul,eval_X,Polynomial.eval_sub,it_eval,hp.eq,eval_X,sub_self] at ht
  exact mul_ne_zero hv hw ht

theorem large_period (hμ : Aperiodic μ) (N : ℕ) :
    ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → ∀ n : ℕ, 0 < n → IsPeriodicPt (value P) n v →
      N < minimalPeriod (value P) v := by
  have h' : ∀ᶠ v in 𝓝 (0:ℂ), ∀ j ∈ Icc 1 N, v ≠ 0 → ¬ IsPeriodicPt (value P) j v :=
    (eventually_all_finite (finite_Icc 1 N)).mpr (fun j hj => h.isolated hμ hj.1)
  filter_upwards [h'] with v hv he n hn hp
  exact lt_of_not_ge (fun ht => hv _ ⟨hp.minimalPeriod_pos hn,ht⟩ he
    (isPeriodicPt_minimalPeriod _ _))

end Normalized

end
end ANNS.ChapterIII.SmallCycles
