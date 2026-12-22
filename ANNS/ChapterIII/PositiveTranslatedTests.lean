module

public import ANNS.ChapterIII.WeakDistributionLimit
public import ANNS.ChapterIII.PositivePotentialCurrent

/-! # ANNS III.2.118. The (1,1) positivity condition on ordinary translated tests -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

namespace Regularization
open Plurisubharmonic Plurisubharmonic.Mollifier Plurisubharmonic.Representation

set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable (T : Current Ω) (χ : Test Ω) {s t r : ℝ} {g : H n → ℝ}

open Positivity
open scoped ComplexOrder

def TracePositive : Prop :=
  ∀ (v : H n) (φ : RTest Ω), (∀ z,0 ≤ φ z) →
    0 ≤ (T (contractTest v (complexify Ω φ))).re

theorem positive_trace (hn : 1 ≤ n)
    (ht : NonnegativeTests (n-1) (Complex.I • onCurrents Ω .hol
      (onCurrents Ω .anti (T ⊗ₜ[ℂ] (1 : Alg n))))) : TracePositive T := by
  rw [iddbar_current,nonnegative_iff (Positivity.split hn),semipositive_iff hn] at ht
  intro v φ hp
  have h := ht v φ hp
  rw [entry_value] at h
  exact (Complex.nonneg_iff.mp h).1

theorem trace_translate (hg : ContDiff ℝ ∞ g) (v x z : H n) :
    traceDir v (fun w ↦ g (w-x)) z = traceDir v g (z-x) := by
  have e : (fun w ↦ g (w-x)) = reflectAt x (reflectAt 0 g) := by
    ext w
    rw [reflectAt,reflectAt,zero_sub,neg_sub]
  rw [e,trace_reflect (reflect_smooth hg _),trace_reflect hg,zero_sub,neg_sub]

variable {D : Set (H n)} (hi : D ⊆ Ω) (he : ∀ z ∈ D,χ z = 1)

include hi he in
theorem shifted_nonneg (ht : TracePositive T) (h : Room V s D)
    (v : H n) (φ : RTest V) (hp : ∀ z,0 ≤ φ z) (hx : ‖x‖ ≤ s) :
    0 ≤ shifted T χ (trace_smooth v φ.contDiff) x := by
  have hs : tsupport (fun z ↦ φ (z-x)) ⊆ D := by
    intro z hz
    have hz' : z-x ∈ tsupport φ := tsupport_comp_subset_preimage φ
      (continuous_id.sub (continuous_const (y := x))) hz
    exact h _ (φ.tsupport_subset hz') (mem_closedBall.mpr (by rwa [dist_eq_norm,sub_sub_cancel]))
  let ψ : RTest Ω := ⟨fun z ↦ φ (z-x),φ.contDiff.comp (contDiff_id.sub contDiff_const),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x),hs.trans hi⟩
  have hh := ht v ψ (fun z ↦ hp (z-x))
  unfold shifted translate
  rw [paired T χ (contractTest v (complexify Ω ψ))]
  · exact hh
  intro z
  rw [contract_real]
  change χ z * (traceDir v φ (z-x) : ℂ) = (traceDir v (fun w ↦ φ (w-x)) z : ℂ)
  rw [trace_translate φ.contDiff]
  by_cases hz : z ∈ D
  · rw [he z hz,one_mul]
  have hw : z ∉ tsupport ψ := fun h' ↦ hz (hs h')
  have ez : traceDir v (fun w ↦ φ (w-x)) z = 0 := trace_zero v ψ.contDiff hw
  rw [← trace_translate φ.contDiff,ez]
  simp

end Regularization

end ANNS.ChapterIII.LocalDolbeault
