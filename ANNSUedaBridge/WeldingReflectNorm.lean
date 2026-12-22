module

public import ANNSUedaBridge.WeldingSeamExtension

/-! # ANNS III.3.11. A vanishing jump from convergence of moduli alone. -/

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

open MeasureTheory
open ANNS.ChapterII.CauchyOperator
open ANNS.ChapterIII.Uniformization.Planar
open scoped ENNReal
variable {D : Set ℂ} {u : ℂ → ℝ}

open scoped ComplexConjugate Interval
variable {p q p₁ p₂ q₁ q₂ : ℝ}

def seamReflect (f : ℂ → ℂ) (z : ℂ) :=
  if 0 < z.im then f z else if z.im < 0 then conj ((f (conj z))⁻¹) else 0

theorem track_conj (p t : ℝ) : conj (track p (-t)) = track p t := by
  simp [track]

theorem jump_norm (z : ℂ) (i : z ≠ 0) :
    ‖z - (conj z)⁻¹‖ = ‖(‖z‖:ℂ)^2 - 1‖ / ‖z‖ := by
  have a : conj z ≠ 0 := by simpa using i
  apply (eq_div_iff (norm_ne_zero_iff.mpr i)).mpr
  calc
    _ = ‖(z - (conj z)⁻¹) * conj z‖ := by rw [norm_mul,RCLike.norm_conj]
    _ = _ := by rw [sub_mul,inv_mul_cancel₀ a,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]

theorem jump_of_norm (e : Tendsto (fun t => ‖f (track p t)‖) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    NoJump (seamReflect f) p := by
  have l : Tendsto (fun t => ‖(‖f (track p t)‖:ℂ)^2 - 1‖ / ‖f (track p t)‖)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! (((e.ofReal.pow 2).sub_const (1:ℂ)).norm.div e one_ne_zero)
  unfold NoJump
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin,e.eventually (lt_mem_nhds zero_lt_one)] with t h m
  have i : 0 < t := h
  rw [seamReflect,seamReflect,track_im,track_im,ite_eq_left i,ite_eq_right (not_lt.mpr (neg_nonpos.mpr i.le)),
    ite_eq_left (neg_lt_zero.mpr i),track_conj,map_inv₀,jump_norm _ (norm_pos_iff.mp m)]

end Welding
end
end ANNS.ChapterIII.Dynamics
